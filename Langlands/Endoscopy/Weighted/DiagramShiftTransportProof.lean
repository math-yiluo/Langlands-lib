import Langlands.Endoscopy.Weighted.DiagramShiftTransport
import Langlands.Endoscopy.Weighted.DiagramToralTransportProof
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection

/-! # Transport of the central shift along an isomorphism of Levi groups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open LocalDuality CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramShiftTransport

set_option backward.isDefEq.respectTransparency false

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p} {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  (q : n.group ≅ H)

omit [LocallyOfFiniteType H.X.hom] in
/-- The pinned isomorphism acts on the split torus by the base change of the identity. -/
private theorem coweight_id (y : n.datum.Y) :
    (n.pin.transportIso q).rootDatumEquiv.coweightEquiv y = y := by
  change y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (𝟙 n.pin.torus) = y
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem moved_root (i : n.datum.I) (y : n.datum.Y) :
    (n.moved q).datum.datum.root' i y = n.datum.datum.root' i y := by
  let e := (n.pin.transportIso q).rootDatumEquiv
  have he : e.coweightEquiv.symm y = y :=
    e.coweightEquiv.injective ((e.coweightEquiv.apply_symm_apply y).trans (coweight_id q y).symm)
  have hr := e.root'_coweightEquiv i y
  rw [he] at hr
  exact hr

private theorem moved_star (σ : K ≃ₐ[F] K) :
    (pinningStar (n.moved q).pin σ).val.coweightEquiv =
      (pinningStar n.pin σ).val.coweightEquiv := by
  apply LinearEquiv.ext
  intro y
  let e := (n.pin.transportIso q).rootDatumEquiv
  have he := congrArg (fun z : n.pin.rootDatum.Equiv (n.moved q).pin.rootDatum =>
    z.coweightEquiv y) ((n.pin.transportIso q).rootDatumEquiv_comp_starAction σ)
  change (pinningStar n.pin σ).val.coweightEquiv (e.coweightEquiv y) =
    e.coweightEquiv ((pinningStar (n.moved q).pin σ).val.coweightEquiv y) at he
  rw [show e.coweightEquiv y = y from coweight_id q y,
    show ∀ z, e.coweightEquiv z = z from coweight_id q] at he
  exact he.symm

private theorem moved_chamber (hn : n.RationalChamber) : (n.moved q).RationalChamber := by
  intro σ
  apply RootPairing.Equiv.coweightHom_injective
  apply congrArg MulOpposite.op
  change (n.pin.galoisAction σ).coweightEquiv = (pinningStar (n.moved q).pin σ).val.coweightEquiv
  rw [moved_star, hn]

private theorem moved_cover (D : DiagramShiftData I n) :
    IsAmbientLeviCover (p := p) (n := n.moved q) (D.f ≫ q.hom) := by
  obtain ⟨G, B, C, d, π, A, j, i, k, hc, hs, hi, hk, hsq, hr⟩ := D.cover
  have he : SubgroupFunctor.range (q.inv ≫ i) = SubgroupFunctor.range i :=
    SubgroupFunctor.range_iso_comp q.symm i
  refine ⟨G, B, C, d, π, A, j, q.inv ≫ i, k, hc, hs, ⟨?_, he.trans hi.2⟩, hk, ?_, ?_⟩
  · have := hi.1
    rw [Grp.comp_hom_hom]
    infer_instance
  · rw [Category.assoc, Iso.hom_inv_id_assoc, hsq]
  · rw [he, hr]

variable (D : DiagramShiftData I n)

/-- Use the same central cocharacters, now in the kernels of the transported roots. -/
private def movedCenter : centralLattice g.datum →ₗ[ℤ] centralLattice (n.moved q).datum :=
  ((centralLattice n.datum).subtype.comp D.center).codRestrict _ (by
    intro z
    have hz := (D.center z).property
    simp only [centralLattice, Submodule.mem_iInf, LinearMap.mem_ker] at hz ⊢
    intro i
    exact (moved_root q i (D.center z).val).trans (hz i))

private theorem moved_inclusion : (n.moved q).pin.toSplitPinning.inclusion =
    n.pin.toSplitPinning.inclusion ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map q.hom :=
  (GroupScheme.baseChange (algebraBaseMap F K)).map_comp n.pin.inclusion q.hom

private theorem moved_torus :
    IsLeviTorusMap (p := p) (n := n.moved q) (D.f ≫ q.hom) D.coverMap := by
  intro y
  have hy := congrArg (fun f => f ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map q.hom)
    (D.torus y)
  rw [CategoryTheory.Functor.map_comp, moved_inclusion]
  simp only [Category.assoc] at hy
  exact hy

private theorem moved_center_star (σ : K ≃ₐ[F] K) (z : centralLattice g.datum) :
    movedCenter q D (diagramCenterAction g.datum (pinningStar g.pin σ).val z) =
      diagramCenterAction (n.moved q).datum (pinningStar (n.moved q).pin σ).val
        (movedCenter q D z) := by
  apply Subtype.ext
  change (D.center (diagramCenterAction g.datum (pinningStar g.pin σ).val z)).val =
    (pinningStar (n.moved q).pin σ).val.coweightEquiv.symm (D.center z).val
  rw [D.star, moved_star]
  rfl

/-- Move only the target of the cover. -/
private def movedShift : DiagramShiftData I (n.moved q) where
  f := D.f ≫ q.hom
  cover := moved_cover q D
  inner := D.inner
  torus := moved_torus q D
  index := D.index
  roots i y := (moved_root q (D.index i) (D.inner y)).trans (D.roots i y)
  center := movedCenter q D
  central := D.central
  star := moved_center_star q D

private theorem moved_based (hD : D.Based) : (movedShift q D).Based := by
  refine ⟨fun i => (hD.1 i).trans ((n.pin.transportIso q).base_iff (D.index i)), ?_⟩
  intro i
  refine (hD.2 i).trans ?_
  change n.pin.rootDatum.coroot (D.index i) = n.pin.rootDatum.coroot (D.index i) ≫
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map (𝟙 n.pin.torus)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The two central vectors evaluate equally on each character of the common torus. -/
private theorem moved_vector (w : DiagramCenter K g.datum) (χ : n.datum.X) :
    diagramCentralVector (n.moved q).pin ((movedShift q D).center.baseChange K w) χ =
      diagramCentralVector n.pin (D.center.baseChange K w) χ := by
  unfold diagramCentralVector
  induction w using TensorProduct.inductionOn with
  | tmul c z =>
    simp only [LinearMap.baseChange_tmul, DiagramLieCoverLattice.toral_tmul]
    have he : (n.moved q).pin.rootDatum.toLinearMap χ (D.center z).val =
        n.pin.rootDatum.toLinearMap χ (D.center z).val := by
      rw [(n.moved q).pin.isRootDatum.1, n.pin.isRootDatum.1]
      rfl
    exact congrArg (fun e : ℤ => c * (e : K)) he
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem moved_shift (Z : n.lie) (X : p.lie) :
    (movedShift q D).shift (Lie.targetMapLinear q.hom F Z) X =
      Lie.targetMapLinear q.hom F (D.shift Z X) := by
  change Lie.targetMapLinear (D.f ≫ q.hom) F X + _ = _
  rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, DiagramShiftData.shift, map_add]

/-- The inverse isomorphism supplies a preimage on every test scheme. -/
private theorem points_surjective {S : Scheme} {G G' : GroupScheme S} (e : G ≅ G')
    {T : Over S} (x : T ⟶ G'.X) : ∃ y : T ⟶ G.X, y ≫ e.hom.hom.hom = x := by
  refine ⟨x ≫ e.inv.hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

private theorem moved_tangent (t : lieKernel n.pin.toSplitPinning.torus.toGrp K) :
    Additive.ofMul (Lie.kernelBaseChangeEquiv F K H K
      (Lie.targetMap (n.moved q).pin.toSplitPinning.inclusion K t)) =
    Lie.targetMapLinear q.hom K (Additive.ofMul (Lie.kernelBaseChangeEquiv F K n.group K
      (Lie.targetMap n.pin.toSplitPinning.inclusion K t))) := by
  rw [moved_inclusion, DiagramToralTransportProof.targetMap_comp]
  exact congrArg Additive.ofMul (Lie.kernelBaseChangeEquiv_target q.hom
    (Lie.targetMap n.pin.toSplitPinning.inclusion K t))

/-- The isomorphism preserves and reflects both toral conjugacy and adjoint fixedness. -/
private theorem moved_central (w : DiagramCenter K g.datum) (Z : n.lie) :
    IsDiagramCentralLie (n.moved q).pin ((movedShift q D).center.baseChange K w)
      (Lie.targetMapLinear q.hom F Z) ↔
    IsDiagramCentralLie n.pin (D.center.baseChange K w) Z := by
  have hi : Function.Injective (Lie.targetMapLinear q.hom K) := (Lie.targetEquiv q K).injective
  have hb := lieKernelMapLinear_targetMapLinear q.hom (Algebra.ofId F K) Z
  have had (r : Lie.AffinePoints n.group K) :
      adjoint H K (r ≫ q.hom.hom.hom)
        (lieKernelMapLinear H (Algebra.ofId F K) (Lie.targetMapLinear q.hom F Z)) =
      Lie.targetMapLinear q.hom K (adjoint n.group K r
        (lieKernelMapLinear n.group (Algebra.ofId F K) Z)) := by
    rw [hb, adjoint_comp_targetMapLinear]
  constructor
  · rintro ⟨⟨t, ht, r, hr⟩, hf⟩
    obtain ⟨s, rfl⟩ := points_surjective q r
    refine ⟨⟨t, fun χ => (ht χ).trans (moved_vector q D w χ), s, hi ?_⟩, fun u => hi ?_⟩
    · exact (had s).symm.trans (hr.trans (moved_tangent q t))
    · exact (had u).symm.trans ((hf _).trans hb)
  · rintro ⟨⟨t, ht, r, hr⟩, hf⟩
    refine ⟨⟨t, fun χ => (ht χ).trans (moved_vector q D w χ).symm, r ≫ q.hom.hom.hom, ?_⟩, ?_⟩
    · exact (had r).trans
        ((congrArg (Lie.targetMapLinear q.hom K) hr).trans (moved_tangent q t).symm)
    · intro u
      obtain ⟨s, rfl⟩ := points_surjective q u
      exact (had s).trans ((congrArg (Lie.targetMapLinear q.hom K) (hf s)).trans hb.symm)

private theorem moved_transports (Zbar : g.lie) (Z : n.lie) :
    (movedShift q D).Transports Zbar (Lie.targetMapLinear q.hom F Z) ↔ D.Transports Zbar Z :=
  exists_congr fun w => and_congr_right fun _ => moved_central q D w Z

variable {M : GroupScheme (Spec (CommRingCat.of F))}

/-- Conjugation by a member of the image can be removed when computing the image. -/
private theorem map_conj_mul {G : Type*} [Group G] {N : Subgroup G} {d : G}
    (hd : d ∈ N) (y : G) :
    N.map (MulAut.conj (y * d)).toMonoidHom = N.map (MulAut.conj y).toMonoidHom := by
  have h : N.map (MulAut.conj d).toMonoidHom = N :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (N.le_normalizer hd)
  calc
    _ = (N.map (MulAut.conj d).toMonoidHom).map (MulAut.conj y).toMonoidHom := by
      rw [Subgroup.map_map, map_mul]
      rfl
    _ = _ := by rw [h]

omit [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] in
private theorem moved_range (u : n.group ⟶ M) (v : H ⟶ M) (c : M ≅ M)
    (hq : q.hom ≫ v = u ≫ c.hom) (y d : M.affinePoints (CommAlgCat.of F K))
    (hd : d ∈ (n.group.affinePointsTarget u (CommAlgCat.of F K)).range)
    (hc : M.affinePointsTarget c.hom (CommAlgCat.of F K) = (MulAut.conj (y * d)).toMonoidHom) :
    (H.affinePointsTarget v (CommAlgCat.of F K)).range =
      (n.group.affinePointsTarget u (CommAlgCat.of F K)).range.map (MulAut.conj y).toMonoidHom := by
  rw [← map_conj_mul hd, ← hc, MonoidHom.map_range]
  have hs (x : n.group.affinePoints (CommAlgCat.of F K)) :
      (x ≫ q.hom.hom.hom) ≫ v.hom.hom = (x ≫ u.hom.hom) ≫ c.hom.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, hq, Grp.comp_hom_hom, Category.assoc]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := points_surjective q x
    exact ⟨w, (hs w).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x ≫ q.hom.hom.hom, hs x⟩

variable [IsAffineHom M.X.hom] [Infinite K]

/-- Test the comparison only on a split torus, so the ambient group need only be affine. -/
private theorem on_split_torus {T : GroupScheme (Spec (CommRingCat.of K))}
    (hT : IsSplitTorus T) (j : T ⟶ baseChanged F K M) (c : M ≅ M)
    (z : M.affinePoints (CommAlgCat.of F K))
    (hc : M.affinePointsTarget c.hom (CommAlgCat.of F K) = (MulAut.conj z).toMonoidHom) :
    j ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map c.hom =
      j ≫ ((baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm z)).hom := by
  have : IsAffineHom (baseChanged F K M).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))
  have : IsAffine (baseChanged F K M).X.left := isAffine_of_isAffineHom (baseChanged F K M).X.hom
  refine Grp.hom_ext _ _ (hT.hom_ext_kpoints ?_)
  intro x
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  change rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map c.hom) (x ≫ j.hom.hom) =
    rationalPoints.map ((baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm z)).hom
      (x ≫ j.hom.hom)
  apply (baseChangeCoeffEquiv F K M).injective
  rw [baseChangeCoeffEquiv_map, hc, rationalPoints_map_innerIso]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv,
    MulEquiv.apply_symm_apply]

/-- Keep the original torus isomorphism, multiplying the correction on the left by `d`. -/
private theorem moved_transport (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M)
    (u : n.group ⟶ M) (v : H ⟶ M) (c : M ≅ M) (hq : q.hom ≫ v = u ≫ c.hom)
    {N : Subgroup (M.affinePoints (CommAlgCat.of F K))}
    (hu : IsDiagramTorusTransport g n (M := M) i u D.inner N 1)
    (y d : M.affinePoints (CommAlgCat.of F K)) (hd : d ∈ N)
    (hc : M.affinePointsTarget c.hom (CommAlgCat.of F K) = (MulAut.conj (y * d)).toMonoidHom) :
    IsDiagramTorusTransport g (n.moved q) (M := M) i v (movedShift q D).inner N y := by
  obtain ⟨s, hs, a, ha, he⟩ := hu
  refine ⟨s, hs, d * a, N.mul_mem hd ha, ?_⟩
  rw [one_mul] at he
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let e := baseChangeCoeffEquiv F K M
  let J := baseChanged F K M
  change CommGroupScheme.groupHom s.hom ≫ B.map (n.pin.inclusion ≫ q.hom) ≫ B.map v = _
  calc
    _ = (CommGroupScheme.groupHom s.hom ≫ n.pin.toSplitPinning.inclusion ≫ B.map u) ≫
        B.map c.hom := by
      rw [B.map_comp, Category.assoc, ← B.map_comp q.hom v, hq, B.map_comp,
        Category.assoc, Category.assoc]
      rfl
    _ = (i ≫ (J.innerIso (e.symm a)).hom) ≫ B.map c.hom := by rw [he]
    _ = (i ≫ (J.innerIso (e.symm a)).hom) ≫ (J.innerIso (e.symm (y * d))).hom :=
      on_split_torus g.pin.isSplitTorus _ c (y * d) hc
    _ = i ≫ (J.innerIso (e.symm (y * (d * a)))).hom := by
      rw [Category.assoc, ← innerIso_mul_hom, ← map_mul, mul_assoc]

end DiagramShiftTransport

open DiagramShiftTransport in
/-- Transport the shift, the central Lie parameter and the corrected torus comparison together. -/
theorem diagramShiftTransport : DiagramShiftTransportStatement := by
  intro F K _ _ _ _ _ m a h b g p n L I D H _ _ q n' t
  refine ⟨movedShift q D, rfl, fun _ => rfl, moved_based q D, moved_chamber q,
    moved_transports q D, moved_shift q D, ?_⟩
  intro M _ i u v c hq A N hu y d hd hc
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  exact ⟨moved_transport q D i u v c hq hu y d hd hc, moved_range q u v c hq y d hd hc⟩

end Langlands.Endoscopy.Weighted
