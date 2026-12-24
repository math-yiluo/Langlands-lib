import Langlands.Endoscopy.TransferFactor.WeilTorusTransportStatements
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle
import Langlands.Endoscopy.Cover.PinnedDualCentralizer
import Langlands.Endoscopy.Cover.PinnedDualGroupChange
import Langlands.GroupScheme.Reductive.RootDatumWeylComparison
import Langlands.GroupScheme.Torus.WeylImageFinite

/-! # Endoscopic root correspondence for the Weil transfer data

Compare the two reflections along a common dual root in the finite normalizer image
of the ambient complex group (Langlands–Shelstad, §§1.2–1.3).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

open Cover Generic

universe u v w

namespace RootCorrespondence

/-- Transport automorphisms to the cocharacter lattice using the weight equivalence. -/
private def transport {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃ₗ[ℤ] N) :
    (M ≃ₗ[ℤ] M) →* (N ≃ₗ[ℤ] N) where
  toFun g := e.symm.trans (g.trans e)
  map_one' := LinearEquiv.ext e.apply_symm_apply
  map_mul' g h := by
    ext x
    change e (g (h (e.symm x))) = e (g (e.symm (e (h (e.symm x)))))
    rw [LinearEquiv.symm_apply_apply]

section Pinned

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W} (D : PinnedDualGroup P b L)

local instance monoInclusion : Mono D.pinning.inclusion.hom.hom.left :=
  D.pinning.isMaximalTorus.2.1.mono

private theorem transport_reflection (i : I) :
    transport D.datum.weightEquiv
      (D.pinning.rootDatum.reflection (D.datum.indexEquiv.symm i)) = P.coreflection i := by
  apply LinearEquiv.ext
  intro y
  change D.datum.weightEquiv (D.pinning.rootDatum.reflection (D.datum.indexEquiv.symm i)
    (D.datum.weightEquiv.symm y)) = _
  rw [D.datum.weightEquiv_reflection, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Conjugation on the embedded dual torus is pullback along the inverse Weyl action
on its characters, transported by the root datum of the pinning. -/
private theorem conj_torus (n : normalizerPoints D.pinning.inclusion) (t : SplitDual F K T) :
    D.matrix n * D.torusEmbedding t * (D.matrix n)⁻¹ =
      D.torusEmbedding (t.comp (transport D.datum.weightEquiv
        (weylAction D.pinning.inclusion n)⁻¹).toLinearMap.toAddMonoidHom.toMultiplicative) := by
  let σ := normalizingAut D.pinning.inclusion n
  have hσ : IsNormalizingPoint D.pinning.inclusion n σ :=
    isNormalizingPoint_normalizingAut D.pinning.inclusion n
  have hconj : (n : rationalPoints D.group) *
      rationalPoints.map D.pinning.inclusion (D.torusPoint t) * (n : rationalPoints D.group)⁻¹ =
      rationalPoints.map D.pinning.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom σ.hom) (D.torusPoint t)) := by
    have h := congrArg (fun f : D.pinning.torus.toGrp ⟶ D.group => D.torusPoint t ≫ f.hom.hom) hσ
    simp only [Grp.comp_hom_hom, ← Category.assoc] at h
    rw [comp_innerIso_hom] at h
    simpa only [rationalPoints.map_apply, D.group.constantPoint_self] using h
  let a := transport D.datum.weightEquiv (weylAction D.pinning.inclusion n)⁻¹
  have hchar : rationalPoints.map (CommGroupScheme.groupHom σ.hom) (D.torusPoint t) =
      D.torusPoint (t.comp a.toLinearMap.toAddMonoidHom.toMultiplicative) := by
    apply D.pinning.isSplitTorus.eq_of_characterValues_eq
    intro χ
    rw [characterValues_map_groupHom, D.characterValues_torusPoint,
      D.characterValues_torusPoint]
    change _ = (t (ofAdd (D.datum.weightEquiv ((weylAction D.pinning.inclusion n)⁻¹
      (D.datum.weightEquiv.symm (D.datum.weightEquiv χ))))) : ℂ)
    rw [LinearEquiv.symm_apply_apply]
    rfl
  simp only [PinnedDualGroup.torusEmbedding, MonoidHom.comp_apply]
  rw [← map_inv, ← map_mul, ← map_mul, hconj, hchar]

/-- On the complex points, the matrix normalizer condition detects the algebraic one.
Surjectivity of `torusPoint` identifies the entire group of torus points. -/
private theorem normalizes_iff (n : rationalPoints D.group) :
    D.matrix n ∈ Subgroup.normalizer (Set.range D.torusEmbedding) ↔
      n ∈ normalizerPoints D.pinning.inclusion := by
  have mem (y : rationalPoints D.group) : D.matrix y ∈ Set.range D.torusEmbedding ↔
      y ∈ (SubgroupFunctor.range D.pinning.inclusion).carrier (Over.mk (𝟙 _)) := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨D.torusPoint t, D.matrix_injective ht⟩
    · intro hy
      obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hy
      obtain ⟨t, rfl⟩ := D.torusPoint_surjective s
      exact ⟨t, rfl⟩
  have hle : D.torusEmbedding.range ≤ D.matrix.range := by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  have heq : D.torusEmbedding.range.comap D.matrix =
      (SubgroupFunctor.range D.pinning.inclusion).carrier (Over.mk (𝟙 _)) :=
    Subgroup.ext mem
  change n ∈ (Subgroup.normalizer (D.torusEmbedding.range : Set _)).comap D.matrix ↔ _
  rw [Subgroup.comap_normalizer_eq_of_le_range hle, heq,
    (normalizerPointsInfiniteField ℂ D.group D.pinning.isConnectedReductive
      D.pinning.torus D.pinning.inclusion
      ⟨D.pinning.isSplitTorus, D.pinning.isMaximalTorus.2.1⟩).1]

/-- For any matrix normalizing the pinned torus in the ambient group, the induced
lattice map and each coreflection belong to the same finite group. -/
private theorem action_of_normalizer (g : ComplexGL L.n) (hg : (g, (1 : W)) ∈ L.group)
    (hn : g ∈ Subgroup.normalizer (Set.range D.torusEmbedding)) (i : I) :
    let Y := cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    ∃ a : Y ≃ₗ[ℤ] Y, IsOfFinOrder (P.coreflection i * a) ∧ ∀ t : SplitDual F K T,
      g * D.torusEmbedding t * g⁻¹ =
        D.torusEmbedding (t.comp a.toLinearMap.toAddMonoidHom.toMultiplicative) := by
  change g ∈ L.dual at hg
  rw [D.dual_eq] at hg
  obtain ⟨x, rfl⟩ := hg
  let n : normalizerPoints D.pinning.inclusion := ⟨x, (normalizes_iff D x).mp hn⟩
  refine ⟨transport D.datum.weightEquiv (weylAction D.pinning.inclusion n)⁻¹, ?_,
    conj_torus D n⟩
  let : Smooth D.group.X.hom := D.pinning.isConnectedReductive.smooth
  let : Finite (weylImage D.pinning.inclusion) := splitTorusWeylImageFinite ℂ D.group
    D.pinning.torus D.pinning.isSplitTorus D.pinning.inclusion D.pinning.isMaximalTorus.2.1
  obtain ⟨m, hm⟩ := D.pinning.isRootDatum.exists_reflectionRepresentative
    (D.datum.indexEquiv.symm i)
  let r : weylImage D.pinning.inclusion := ⟨_, m, hm⟩
  let s : weylImage D.pinning.inclusion := ⟨_, n, rfl⟩
  rw [← transport_reflection D i, ← map_mul]
  exact (transport D.datum.weightEquiv).isOfFinOrder
    ((weylImage D.pinning.inclusion).subtype.isOfFinOrder (isOfFinOrder_of_finite (r * s⁻¹)))

private theorem lift_reflection (i : I) :
    ∃ g : ComplexGL L.n, (g, (1 : W)) ∈ L.group ∧
      g ∈ Subgroup.normalizer (Set.range D.torusEmbedding) ∧ ∀ t : SplitDual F K T,
      g * D.torusEmbedding t * g⁻¹ =
        D.torusEmbedding (t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative) := by
  obtain ⟨n, hn⟩ := D.pinning.isRootDatum.exists_reflectionRepresentative
    (D.datum.indexEquiv.symm i)
  refine ⟨D.matrix n, D.matrix_mem_group n, (normalizes_iff D n).mpr n.2, fun t => ?_⟩
  rw [conj_torus, hn, RootPairing.reflection_inv, transport_reflection]

end Pinned

section Lattices

variable {I J X Y XH YH : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup XH] [AddCommGroup YH]
  (P : RootPairing I ℤ X Y) (Q : RootPairing J ℤ XH YH) (ℓ : YH →+ Y)

/-- Positive coroot compatibility implies compatibility for either sign. -/
private theorem coroot_image (b : Q.Base)
    (hp : ∀ j, b.IsPos j → ∃ i, ℓ (Q.coroot j) = P.coroot i) (j : J) :
    ∃ i, ℓ (Q.coroot j) = P.coroot i := by
  rcases RootPairing.Base.IsPos.or_neg b j with h | h
  · exact hp j h
  obtain ⟨i, hi⟩ := hp (Q.reflectionPerm j j) h
  rw [Q.coroot_reflectionPerm, Q.coreflection_apply_self, map_neg] at hi
  obtain ⟨k, hk⟩ := P.neg_mem_range_coroot_iff.mp ⟨i, hi.symm⟩
  exact ⟨k, hk.symm⟩

include P in
/-- Both actions are computed on the same matrix torus. Its complex points separate
cocharacters, so the comparison holds on the lattices. -/
private theorem intertwine {n : ℕ}
    (jG : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (jH : (Multiplicative YH →* ℂˣ) →* ComplexGL n) (hinj : Function.Injective jH)
    (ht : ∀ t : Multiplicative Y →* ℂˣ, jH (t.comp ℓ.toMultiplicative) = jG t)
    (g : ComplexGL n) (a : Y ≃ₗ[ℤ] Y) (j : J)
    (hG : ∀ t, g * jG t * g⁻¹ = jG (t.comp a.toLinearMap.toAddMonoidHom.toMultiplicative))
    (hH : ∀ t, g * jH t * g⁻¹ =
      jH (t.comp (Q.coreflection j).toLinearMap.toAddMonoidHom.toMultiplicative)) :
    ∀ y, a (ℓ y) = ℓ (Q.coreflection j y) := by
  intro y
  apply DualTits.eq_of_forall_dual P
  intro t
  have h := hG t
  rw [← ht, ← ht, hH] at h
  exact DFunLike.congr_fun (hinj h.symm) (ofAdd y)

/-- The product fixes the common coroot and translates each `ℓ y` by a multiple of
that coroot. Finite order forces the multiple to vanish, even in central directions. -/
private theorem pairing_eq (i : I) (j : J) (hij : ℓ (Q.coroot j) = P.coroot i)
    (a : Y ≃ₗ[ℤ] Y) (hfin : IsOfFinOrder (P.coreflection i * a))
    (ha : ∀ y, a (ℓ y) = ℓ (Q.coreflection j y)) (y : YH) :
    P.root' i (ℓ y) = Q.root' j y := by
  let p := P.coreflection i * a
  let d := Q.root' j y - P.root' i (ℓ y)
  have hfix : p (P.coroot i) = P.coroot i := by
    unfold p
    rw [← hij, LinearEquiv.mul_apply, ha, Q.coreflection_apply_self,
      map_neg, hij, map_neg, P.coreflection_apply_self, neg_neg]
  have hstep : p (ℓ y) = ℓ y + d • P.coroot i := by
    change P.coreflection i (a (ℓ y)) = _
    rw [ha, Q.coreflection_apply, map_sub, map_zsmul, hij, map_sub, map_smul,
      P.coreflection_apply_self, P.coreflection_apply]
    unfold d
    module
  have hp (m : ℕ) : (p ^ m) (ℓ y) = ℓ y + (m : ℤ) • (d • P.coroot i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih, map_add, map_smul, map_smul, hfix, hstep]
      simp only [Nat.cast_succ, add_smul, one_smul]
      abel
  obtain ⟨m, hm, he⟩ := hfin.exists_pow_eq_one
  change p ^ m = 1 at he
  have hz := hp m
  rw [he] at hz
  change ℓ y = ℓ y + (m : ℤ) • (d • P.coroot i) at hz
  have hz := add_left_cancel ((hz.symm).trans (add_zero (ℓ y)).symm)
  have h := congrArg (P.root' i) hz
  have htwo : P.root' i (P.coroot i) = 2 := P.root_coroot_two i
  simp only [map_zero, map_smul, smul_eq_mul, htwo] at h
  have hd := (mul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr hm.ne')
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (by norm_num))).symm

end Lattices
end RootCorrespondence

open RootCorrespondence

/-- Langlands–Shelstad, §1.3, for the fixed Weil transfer data. -/
theorem endoscopicRootCorrespondence : EndoscopicRootCorrespondenceStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
    sH hd j
  obtain ⟨jG, xG, Ĝ, -, hjG, -, hG, hc⟩ := hd.dualG
  obtain ⟨xH, hconn, Ĥ, -, hjH, -, hH⟩ := hd.dualH
  obtain ⟨i, hij⟩ := coroot_image dG.toSplitPinning.rootDatum dH.toSplitPinning.rootDatum
    ℓ dH.toSplitPinning.base (fun k hk => by
      obtain ⟨l, -, hl⟩ := hc.positive k hk
      exact ⟨l, hl⟩) j
  refine ⟨i, hij, ?_⟩
  have hr : Set.range jG = Set.range jH := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, hc.torus t⟩
    · rintro _ ⟨t, rfl⟩
      apply hG.1.centralizer_le _ (D.le (hH.1.torus_mem t))
      intro s
      rw [← hc.torus, ← map_mul, ← map_mul]
      exact congrArg jH (mul_comm t _)
  obtain ⟨g, hg, hn, hactH⟩ := lift_reflection Ĥ j
  have hnG : g ∈ Subgroup.normalizer (Set.range jG) := by
    rw [hr, hjH]
    exact hn
  subst jG jH
  obtain ⟨a, hfin, hactG⟩ := action_of_normalizer Ĝ g (D.le hg) hnG i
  exact pairing_eq dG.toSplitPinning.rootDatum dH.toSplitPinning.rootDatum ℓ i j hij a hfin
    (intertwine dG.toSplitPinning.rootDatum dH.toSplitPinning.rootDatum ℓ Ĝ.torusEmbedding Ĥ.torusEmbedding
      hH.1.injective hc.torus g a j hactG hactH)

end Langlands.Endoscopy.TransferFactor.Weil
