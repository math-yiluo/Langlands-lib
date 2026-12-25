import Langlands.Endoscopy.Transfer.OrdinaryDiscriminant
import Langlands.Stabilization.Geometric.WeylBaseChange
import Langlands.Stabilization.Conventions.ArchOrbitalProof
import Langlands.GroupScheme.Reductive.SplitRootLieLineProof
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Torus.WeightDecomposition
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjection

/-! # From the moving determinant to the ordinary root product -/

noncomputable section
open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Ordinary

open Langlands.GroupScheme GaloisPointComparison SimultaneousTransfer
open Langlands.Stabilization.Geometric

universe u
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem diagonal_trailing {k V I : Type u} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Fintype I] [DecidableEq k]
    (b : Module.Basis I k V) (A : Module.End k V) (d : I → k)
    (h : ∀ j, A (b j) = d j • b j) :
    (A - 1).charpoly.trailingCoeff = ∏ j with d j ≠ 1, (1 - d j) := by
  classical
  have hm : LinearMap.toMatrix b b (A - 1) = Matrix.diagonal (fun j => d j - 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, Module.End.one_apply, h, map_sub,
      map_smul, b.repr_self]
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij]
  rw [← LinearMap.charpoly_toMatrix _ b, hm, Matrix.charpoly_diagonal, Finset.prod_filter]
  suffices ∀ s : Finset I, (∏ j ∈ s, (X - C (d j - 1))).trailingCoeff =
      ∏ j ∈ s, (if d j ≠ 1 then 1 - d j else 1) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [trailingCoeff]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, trailingCoeff_mul, ih]
    congr 1
    by_cases he : d j = 1
    · simp [he, trailingCoeff]
    · have h0 : (X - C (d j - 1)).coeff 0 ≠ 0 := by simp [sub_eq_zero, Ne.symm he]
      rw [trailingCoeff_eq_coeff_zero h0]
      simp [he]

private theorem split_weyl {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (p : rationalPoints G)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (R : Finset (characterLattice T)) (hR : ∀ a, a ∈ R ↔ a ∈ roots i)
    (d : characterLattice T → k) (h0 : d 0 = 1) (hr : ∀ a ∈ R, d a ≠ 1)
    (hw : ∀ a (y : Additive (lieKernel G k)), y ∈ weightSpace i a →
      adjoint G k (toUnit _ ≫ p) y = d a • y) :
    weylDiscriminant hG p = ∏ a ∈ R, (1 - d a) := by
  classical
  let _ := hG.smooth
  let J := Σ a : characterLattice T, Fin (Module.finrank k (weightSpace i a))
  let b : Module.Basis J k (Additive (lieKernel G k)) :=
    (isInternal_weightSpace_of_isSplitTorus k G T hT i).collectedBasis
      (fun a => Module.finBasis k (weightSpace i a))
  let _ := FiniteDimensional.fintypeBasisIndex b
  have hb (j : J) : b j ∈ weightSpace i j.1 :=
    (isInternal_weightSpace_of_isSplitTorus k G T hT i).collectedBasis_mem
      (fun a => Module.finBasis k (weightSpace i a)) j
  have hd (a) (ha : a ∈ R) : Module.finrank k (weightSpace i a) = 1 := by
    obtain ⟨e⟩ := splitRootLieLine k G hG T hT i hi a ((hR _).mp ha)
    exact e.finrank_eq.symm.trans (Module.finrank_self k)
  change (adjoint G k (toUnit _ ≫ p) - 1).charpoly.trailingCoeff = _
  rw [diagonal_trailing b _ (fun j => d j.1) (fun j => hw _ _ (hb j))]
  have hmem (j : J) (hj : d j.1 ≠ 1) : j.1 ∈ R := by
    apply (hR _).mpr
    refine ⟨fun he => hj (he ▸ h0), ?_⟩
    intro he
    have hv := hb j
    rw [he, Submodule.mem_bot] at hv
    exact b.ne_zero j hv
  refine Finset.prod_bij (fun j _ => j.1)
    (fun j hj => hmem j (Finset.mem_filter.mp hj).2) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,m⟩ ha ⟨b,n⟩ _ he
    change a = b at he
    subst b
    have hn := hd a (hmem ⟨a,m⟩ (Finset.mem_filter.mp ha).2)
    have hm : m = n := by
      apply Fin.ext
      have := m.isLt
      have := n.isLt
      omega
    rw [hm]
  · intro a ha
    have hpos : 0 < Module.finrank k (weightSpace i a) := by rw [hd a ha]; exact Nat.zero_lt_one
    exact ⟨⟨a, 0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr a ha⟩, rfl⟩

section Comparison
variable {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G G₀ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom G₀.X.hom] [LocallyOfFiniteType G.X.hom]
    {p : rationalPoints G} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G₀} {t : Lie.AffinePoints T.toGrp F}

private theorem moving_ordinary (hG : IsConnectedReductive G)
    (hp : TwistedSemisimple (Iso.refl G) p) :
    movingDet (adjointDifferential (Iso.refl G) p) = weylDiscriminant hG p := by
  have hθ : FiniteGeometricOuterOrder (Iso.refl G) := by
    refine ⟨1, Nat.zero_lt_one, 1, ?_⟩
    apply Iso.ext
    simp [innerIso_one_hom]
  have he : adjointDifferential (Iso.refl G) p = adjoint G F (toUnit _ ≫ p) := by
    ext1 y
    rw [adjointDifferential, adjointAt, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
    exact Lie.targetMapLinear_innerIso G p F y
  rw [← Stabilization.Conventions.ArchOrbital.trailing_moving _
    (hp.movingDet_ne_zero hG hθ), he]
  rfl

theorem Presentation.moving (P : Presentation K p i t)
    (hp : TwistedSemisimple (Iso.refl G) p) :
    algebraMap F K (movingDet (adjointDifferential (Iso.refl G) p)) =
      ∏ a ∈ TransferFactor.rootFinset K i,
        (1 - TransferFactor.rootValue (TransferFactor.pointValues F K T t) a) := by
  obtain ⟨e, he⟩ := P.represents
  let hG₀ := P.target
  let _ := hG₀.smooth
  have hK := hG₀.baseChange_fieldPoint (algebraBaseMap F K)
  let _ := hK.isAffineHom
  have hi := (maximalTorusBaseChange F K G₀ T i P.maximal.1 P.maximal.2.1).1 P.maximal
  rw [moving_ordinary P.source hp, ← weylDiscriminant_localize P.source hK e]
  refine split_weyl hK _ P.split _ hi _
    (fun _ => TransferFactor.mem_rootFinset (TransferFactor.roots_baseChange_finite hG₀ i P.split))
    (TransferFactor.rootValue (TransferFactor.pointValues F K T t)) ?_ P.regular ?_
  · simp [TransferFactor.rootValue]
  · intro a y hy
    rw [he]
    exact adjoint_rationalBaseChangePoint_of_mem_weightSpace F K i a hy t

omit [CharZero F] in
private theorem reverse_product {L : Type u} [AddCommGroup L]
    (R : Finset L) (x : Multiplicative L →* Kˣ) (z : F)
    (hz : algebraMap F K z = ∏ a ∈ R, (1 - TransferFactor.rootValue x a))
    (v : AbsoluteValue F ℝ) :
    Real.sqrt (v z) = TransferFactor.weylDiscriminant v R x := by
  classical
  have he : algebraMap F K ((-1) ^ R.card * z) =
      ∏ a ∈ R, (TransferFactor.rootValue x a - 1) := by
    rw [map_mul, map_pow, map_neg, map_one, hz, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp only [neg_one_mul, neg_sub]
  have hd : TransferFactor.descend (∏ a ∈ R, (TransferFactor.rootValue x a - 1)) =
      (-1 : F) ^ R.card * z := by
    unfold TransferFactor.descend
    have hex : ∃ y : F, algebraMap F K y =
        ∏ a ∈ R, (TransferFactor.rootValue x a - 1) := ⟨_, he⟩
    rw [dite_eq_left hex]
    exact (algebraMap F K).injective (hex.choose_spec.trans he.symm)
  rw [TransferFactor.weylDiscriminant, hd, map_mul, map_pow]
  simp

theorem Presentation.absolute (P : Presentation K p i t)
    (hp : TwistedSemisimple (Iso.refl G) p) (v : AbsoluteValue F ℝ) :
    Real.sqrt (v (movingDet (adjointDifferential (Iso.refl G) p))) =
      TransferFactor.weylDiscriminant v (TransferFactor.rootFinset K i)
        (TransferFactor.pointValues F K T t) :=
  reverse_product _ _ _ (P.moving hp) v

end Comparison

theorem ordinaryDiscriminant : OrdinaryDiscriminantStatement.{u} := by
  intro F K _ _ _ _
  constructor
  · intro G G₀ _ _ _ p hp T i t P
    exact ⟨P.moving hp, P.absolute hp⟩
  · intro _ _ _ G G₀ H J _ _ _ _ _ φ E δ p T TH i j f γH P Q
    have hp := p.property.some.semisimple
    have hδ := (auxiliaryProjection H J _ φ E δ).some.semisimple
    unfold deltaIV sqrtDiscriminant sqrtMovingDet TransferFactor.deltaIVOf
    rw [P.absolute hp, Q.absolute hδ, Complex.ofReal_div]

end Langlands.Endoscopy.Transfer.Ordinary
