import Langlands.Stabilization.Elliptic.EllipticTriple
import Langlands.Stabilization.Ordinary.GaloisForm

/-! # From Kottwitz's elliptic data to the global endoscopic setting -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.Galois
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.ClosureMap

variable {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
  (b : ClosureMap F K)

/-- The embedding of algebraic closures underlying a geometric localization. -/
def fieldEmbedding : AlgebraicClosure F →ₐ[F] AlgebraicClosure K where
  toRingHom := (Spec.preimage b.embed.left).hom
  commutes' a := by
    have he := Over.w b.embed
    change b.embed.left ≫ algebraBaseMap F (AlgebraicClosure F) =
      algebraBaseMap K (AlgebraicClosure K) ≫ algebraBaseMap F K at he
    rw [← Spec.map_preimage b.embed.left] at he
    unfold algebraBaseMap at he
    rw [← Spec.map_comp, ← Spec.map_comp] at he
    rw [IsScalarTower.algebraMap_apply F K (AlgebraicClosure K)]
    exact congrArg (fun f => f.hom a) (Spec.map_injective he)

omit [CharZero K] in
theorem fieldEmbedding_res (σ : Field.absoluteGaloisGroup K) :
    decompositionMonoidHom K b.fieldEmbedding σ = b.res σ := by
  rw [decompositionMonoidHom_eq_iff]
  intro x
  have he := congrArg (fun f => f.left) (b.commutes σ)
  change Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ b.embed.left =
    b.embed.left ≫ Spec.map (CommRingCat.ofHom (b.res σ).toAlgHom.toRingHom) at he
  rw [← Spec.map_preimage b.embed.left, ← Spec.map_comp, ← Spec.map_comp] at he
  exact congrArg (fun f => f.hom x) (Spec.map_injective he.symm)

omit [CharZero K] in
theorem res_conjugate (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure K) :
    ∃ g : Gal(AlgebraicClosure F/F), ∀ σ,
      b.res σ = g⁻¹ * decompositionMonoidHom K ι σ * g := by
  obtain ⟨g, hg⟩ := exists_eq_comp_of_normal ι b.fieldEmbedding
  refine ⟨g, fun σ => ?_⟩
  rw [← b.fieldEmbedding_res, hg]
  exact decompositionHom_comp ι g σ

end Langlands.Stabilization.Geometric.ClosureMap

namespace Langlands.Stabilization.Elliptic

variable {W U : Type} [Group W] [Group U] {M : MatrixLGroup W}

private theorem conj_dual {u : ComplexGL M.n} {g : W} (hu : (u, g) ∈ M.group)
    {x : ComplexGL M.n} (hx : x ∈ M.dual) : u * x * u⁻¹ ∈ M.dual := by
  change (x, (1 : W)) ∈ M.group at hx
  change (u * x * u⁻¹, (1 : W)) ∈ M.group
  simpa using M.group.mul_mem (M.group.mul_mem hu hx) (M.group.inv_mem hu)

private theorem inv_conj_center {u : ComplexGL M.n} {g : W} (hu : (u, g) ∈ M.group)
    {z : ComplexGL M.n} (hz : z ∈ center M) : u⁻¹ * z * u ∈ center M := by
  refine ⟨?_, Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
  · simpa using conj_dual (M := M) (u := u⁻¹) (g := g⁻¹) (M.group.inv_mem hu) hz.1
  · have he := Subgroup.mem_centralizer_iff.mp hz.2 _ (conj_dual (M := M) hu hx)
    calc
      x * (u⁻¹ * z * u) = u⁻¹ * ((u * x * u⁻¹) * z) * u := by group
      _ = u⁻¹ * (z * (u * x * u⁻¹)) * u := by rw [he]
      _ = u⁻¹ * z * u * x := by group

/-- Transport the central correction along a conjugation of decomposition maps. -/
theorem IsLocallyTrivialAt.conjugate [TopologicalSpace W]
    {c : W → ComplexGL M.n} (hc : IsCocycle M c) {d d' : U →* W}
    (h : IsLocallyTrivialAt M c d) {g : W} {u : ComplexGL M.n}
    (hu : (u, g) ∈ M.group) (hd : ∀ σ, d' σ = g⁻¹ * d σ * g) :
    IsLocallyTrivialAt M c d' := by
  obtain ⟨z, hz, ht⟩ := h
  refine ⟨u⁻¹ * (z * c g) * u, inv_conj_center (M := M) hu
    ((center M).mul_mem hz (hc.2.1 g)), fun σ x hx => ?_⟩
  let y := u * x * u⁻¹
  have hy : (y, d σ) ∈ M.group := by
    have he : (u, g) * (x, d' σ) * (u, g)⁻¹ = (y, d σ) :=
      Prod.ext rfl (by simp [hd, ← mul_assoc])
    rw [← he]
    exact M.group.mul_mem (M.group.mul_mem hu hx) (M.group.inv_mem hu)
  have he : c g * (u * c (d' σ) * u⁻¹) = c (d σ) * (y * c g * y⁻¹) := by
    have h1 := hc.2.2 (u, g) hu (d' σ)
    have h2 := hc.2.2 (y, d σ) hy g
    exact h1.symm.trans ((congrArg c (show g * d' σ = d σ * g by rw [hd]; group)).trans h2)
  calc
    u⁻¹ * (z * c g) * u * c (d' σ) * x =
        u⁻¹ * z * (c g * (u * c (d' σ) * u⁻¹)) * y * u := by unfold y; group
    _ = u⁻¹ * z * (c (d σ) * (y * c g * y⁻¹)) * y * u := by rw [he]
    _ = u⁻¹ * (z * c (d σ) * y) * c g * u := by group
    _ = u⁻¹ * (y * z) * c g * u := by rw [ht σ y hy]
    _ = x * (u⁻¹ * (z * c g) * u) := by unfold y; group

theorem IsLocallyTrivialAt.cohomologous {c : W → ComplexGL M.n} {d : U →* W}
    (h : IsLocallyTrivialAt M c d) :
    Cohomologous (M.weilPullback d) 1 (c ∘ d) := by
  obtain ⟨z, hz, ht⟩ := h
  refine ⟨z⁻¹, ?_, fun x hx => ?_⟩
  · rw [center_weilPullback]
    exact (center M).inv_mem hz
  · change c (d x.2) = 1 * (z⁻¹ * (x.1 * z⁻¹⁻¹ * x.1⁻¹))
    calc
      _ = z⁻¹ * (z * c (d x.2) * x.1) * x.1⁻¹ := by group
      _ = z⁻¹ * (x.1 * z) * x.1⁻¹ := by rw [ht x.2 x.1 hx]
      _ = _ := by group

variable {F : Type} [Field F] [NumberField F]
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (A : EllipticDatum F L)

/-- Local triviality at the standard embedding gives local triviality for
any geometric closure map at the same place. -/
theorem EllipticDatum.atClosureMap {K : Type} [Field K] [Algebra F K]
    (b : ClosureMap F K) (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    (h : IsLocallyTrivialAt L A.D.cocycle (decompositionMonoidHom K ι)) :
    IsLocallyTrivialAt L A.D.cocycle b.res.toMonoidHom := by
  obtain ⟨g, hg⟩ := b.res_conjugate ι
  obtain ⟨s, _, hs⟩ := A.D.split
  have hu : ((s g).1, g) ∈ L.group := by
    rw [show ((s g).1, g) = s g from Prod.ext rfl (hs g).2.symm]
    exact A.D.le (hs g).1
  exact h.conjugate A.D.isCocycle hu hg

/-- The local Galois group at a complex place is trivial. -/
theorem EllipticDatum.atComplex (w : NumberField.InfinitePlace F) (hw : ¬w.IsReal)
    (b : ClosureMap F w.Completion) :
    IsLocallyTrivialAt L A.D.cocycle b.res.toMonoidHom := by
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw)
  let : IsAlgClosed w.Completion := ⟨fun f => Polynomial.Splits.of_splits_map
    e.toRingHom (IsAlgClosed.splits _) (fun x _ => e.surjective x)⟩
  refine ⟨1, Subgroup.one_mem _, fun σ x _ => ?_⟩
  have hσ : σ = 1 := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨a, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := w.Completion) (K := AlgebraicClosure w.Completion)).2 y
    exact σ.commutes a
  have h1 : A.D.cocycle 1 = 1 := by
    have h := A.D.isCocycle.2.2 1 L.group.one_mem 1
    simpa using (mul_left_cancel (show A.D.cocycle 1 * A.D.cocycle 1 = A.D.cocycle 1 * 1
      from by simpa using h.symm))
  simp [hσ, h1]

end Langlands.Stabilization.Elliptic

namespace Langlands.Endoscopy.Global.Setting

variable {F : Type} [Field F] [NumberField F] (S : Setting F)
  (A B : EllipticDatum F S.galoisL)

theorem fromElliptic_local (v : Place F) :
    IsLocallyTrivialAt S.galoisL A.D.cocycle (S.G.localization v).closure.res.toMonoidHom := by
  cases v with
  | inr v =>
    exact A.atClosureMap _ _ (A.finite_lift v)
  | inl w =>
    by_cases hw : w.IsReal
    · exact A.atClosureMap _ _ (A.real_lift ⟨w, hw⟩)
    · exact A.atComplex w hw _

/-- The prescribed ordinary cocycle is trivial. The actual central cocycle
of the datum is retained, with its local coboundary witnesses. -/
def fromEllipticGalois : S.galoisForm.Datum where
  isCocycle := ⟨continuous_const, fun _ => Subgroup.one_mem _, fun x _ w => by simp⟩
  cocycle := A.D.cocycle
  datum := { A.D with cohomologous := ⟨1, Subgroup.one_mem _, fun x _ => by simp⟩ }
  cocycle_eq := rfl
  locallyCohomologous v := (S.fromElliptic_local A v).cohomologous

/-- The global datum in the original Weil setting. -/
def fromElliptic : S.Datum := S.ofGalois (S.fromEllipticGalois A)

theorem fromElliptic_isElliptic : (S.fromElliptic A).datum.IsElliptic :=
  (S.ofGalois_isElliptic _).mpr A.elliptic

theorem fromElliptic_isEquivalence_iff (x : ComplexGL S.L.n) :
    (S.fromElliptic A).IsEquivalence (S.fromElliptic B) x ↔ A.IsIso B x :=
  (S.fromEllipticGalois A).isEquivalence_weilPullback_iff (S.fromEllipticGalois B)
    S.projection S.localization S.localProjection S.commutes S.dense x

theorem fromElliptic_equivalent_iff :
    (S.fromElliptic A).Equivalent (S.fromElliptic B) ↔ ∃ x, A.IsIso B x :=
  exists_congr (S.fromElliptic_isEquivalence_iff A B)

/-- The automorphism factor computed on either side uses isomorphic groups. -/
def fromEllipticOut : A.D.Out ≃* (S.fromElliptic A).datum.Out :=
  S.ofGaloisOut (S.fromEllipticGalois A)

end Langlands.Endoscopy.Global.Setting
