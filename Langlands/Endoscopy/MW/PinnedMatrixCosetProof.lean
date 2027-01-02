import Langlands.Endoscopy.MW.PinnedMatrixCoset
import Langlands.Endoscopy.SimultaneousTransfer.NormParameters
import Langlands.GroupScheme.Reductive.TwistedStableBorelPair
import Langlands.GroupScheme.JordanComponents.ClosedLift
import Langlands.GroupScheme.Torus.MultiplicativeTypeSemisimplePointsProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.SchemeActionRationalPoints

/-! # Reduction of a semisimple matrix in a pinned coset to the torus -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open private Langlands.GroupScheme.TwistedStableBorelPair.exists_diagonalizable_subgroup_of_matrix
  from Langlands.GroupScheme.Reductive.TwistedStableBorelPair

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace PinnedMatrixCoset
variable {k : Type u} [Field k] [IsAlgClosed k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {n : ℕ}

omit [IsAlgClosed k] in
private theorem diagonalizable_semisimple (L : GroupScheme (Spec (CommRingCat.of k)))
    (Λ : Type u) [AddCommGroup Λ]
    (d : L ≅ (Diagonalizable.groupScheme (CommRingCat.of k) Λ).toGrp)
    (S : MatrixRepresentation L (Fin n)) (y : rationalPoints L) :
    Module.End.IsSemisimple (Matrix.toLin' (S.rationalMatrix y).val) := by
  have : IsAffine (Diagonalizable.groupScheme (CommRingCat.of k) Λ).X.left :=
    isAffine_of_isAffineHom (Diagonalizable.groupScheme (CommRingCat.of k) Λ).X.hom
  have : IsIso d.hom.hom.hom.left := Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) d.hom
  have : IsAffine L.X.left := isAffine_of_isAffineHom d.hom.hom.hom.left
  have hspan := SplittingAssembly.span_of_hopfSpecIso (AffineCoordinates.hopfAlgebra L)
    (Diagonalizable.hopfAlgebra (CommRingCat.of k) Λ)
    (AffineCoordinates.hopfSpecIso L ≪≫ d ≪≫ (Diagonalizable.hopfSpecIso (CommRingCat.of k) Λ).symm)
    AddMonoidAlgebra.span_isGroupLikeElem
  rw [JordanComponents.rationalMatrix_eq_affineMatrix,
    SemisimplePoints.affineMatrix_eq_map_universalMatrix]
  let φ := (algSpec.fullyFaithful.preimage (X := op (CommAlgCat.of k k))
    (Y := op (AffineCoordinates.algebra L))
    (Langlands.AlgebraicGeometry.PointTopology.rationalPointEquiv k L.X y ≫
      (AffineCoordinates.groupSchemeIso L).inv.hom.hom)).unop.hom
  exact SemisimplePoints.isSemisimple_map_of_span_groupLike hspan _
    (SemisimplePoints.comul_universalMatrix_hopf L (S.restrict (AffineCoordinates.groupSchemeIso L).hom))
    (SemisimplePoints.counit_universalMatrix_hopf L _) φ.toLinearMap

private theorem change_representation (R : MatrixRepresentation G (Fin n))
    (hR : IsClosedSubgroup R) (p : rationalPoints G)
    (hp : Module.End.IsSemisimple (Matrix.toLin' (R.rationalMatrix p).val))
    (m : ℕ) (S : MatrixRepresentation G (Fin m)) :
    Module.End.IsSemisimple (Matrix.toLin' (S.rationalMatrix p).val) := by
  obtain ⟨L, ℓ, y, hy, Λ, _, _, ⟨d⟩⟩ :=
    Langlands.GroupScheme.TwistedStableBorelPair.exists_diagonalizable_subgroup_of_matrix R hR p hp
  rw [← hy, ← MatrixRepresentation.rationalMatrix_restrict]
  exact diagonalizable_semisimple L Λ d _ _

variable [IsAffineHom G.X.hom]

omit [IsAlgClosed k] [IsAffineHom G.X.hom] in
private theorem stabilizes {X Y : GroupScheme (Spec (CommRingCat.of k))} (α : G ≅ G)
    (i : X ⟶ G) (j : Y ⟶ G) (w : X ≅ X) (a : X ≅ Y) (v : Y ≅ Y)
    (x p : rationalPoints G) (hi : i ≫ α.hom = w.hom ≫ i)
    (ha : i ≫ (G.innerIso x).hom = a.hom ≫ j)
    (hj : j ≫ (adjointAt α p).hom = v.hom ≫ j) :
    ∃ l : X ≅ X, i ≫ (G.innerIso ((rationalTwist α).conj x p)).hom = l.hom ≫ i := by
  refine ⟨w.symm ≪≫ a ≪≫ v ≪≫ a.symm, ?_⟩
  apply (cancel_epi w.hom).mp
  apply (cancel_mono (G.innerIso x).hom).mp
  have hs : α.hom ≫ (G.innerIso ((rationalTwist α).conj x p)).hom =
      (adjointAt α ((rationalTwist α).conj x p)).hom := rfl
  rw [← Category.assoc w.hom i, ← hi, Category.assoc i α.hom, hs,
    Category.assoc i, adjointAt_conj, ← Category.assoc, ha, Category.assoc, hj]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ha, Iso.inv_hom_id_assoc]

/-- The stable pair calculation of `NormChart.parameter_of_pair` with the twist
itself pinned. Only the ambient pinning enters this calculation. -/
private theorem torus_of_pair (P : SplitPinning G) (a : P.Iso P) (p : rationalPoints G)
    {B : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : B ⟶ G) (j : T.toGrp ⟶ G) (hp : IsBorelPair i j) (b : B ≅ B) (t : T.toGrp ≅ T.toGrp)
    (hi : i ≫ (adjointAt a.groupIso p).hom = b.hom ≫ i)
    (hj : j ≫ (adjointAt a.groupIso p).hom = t.hom ≫ j) :
    ∃ (x : rationalPoints G) (s : rationalPoints P.torus.toGrp),
      rationalPoints.map P.inclusion s = x⁻¹ * p * rationalPoints.map a.groupIso.hom x := by
  have hG := P.isConnectedReductive
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  let C := P.negativeBorelHom
  let J := P.inclusion
  have hCJ : IsBorelPair C J := P.isBorelPair_negativeBorelHom
  obtain ⟨x, f, d, hf, hd⟩ := borelPairConjugacy k G _ _ _ _ _ _ _ _ hCJ hp
  obtain ⟨c, hc⟩ := stabilizes a.groupIso C i a.negativeBorelIso f b x p
    a.negativeBorelIso_hom_comp.symm hf hi
  obtain ⟨e, he⟩ := stabilizes a.groupIso J j (CartanConjugacyDensity.groupIso a.torusIso)
    (CartanConjugacyDensity.groupIso d) t x p a.square hd hj
  let r := (rationalTwist a.groupIso).conj x p
  have hr : r ∈ normalizerPoints J := ⟨CommGroupScheme.isoOfGroupIso e, he⟩
  have hle : SubgroupFunctor.range J ≤ SubgroupFunctor.range C := by
    obtain ⟨f, hf⟩ := hCJ.2.2
    rw [← hf]
    exact SubgroupFunctor.range_comp_le _ _
  have hr' := (weylBorelSimplyTransitive k G P.torus J hCJ.2.1 _ C hCJ.1 hle).2.2 r hr
    (by rw [hc, SubgroupFunctor.range_iso_comp])
  have hm := (mem_torusCentralizer_base_iff J r).mpr ((mem_centralizerPoints J).mp hr')
  rw [maximalTorusCentralizer k G hG P.torus J hCJ.2.1] at hm
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hm
  exact ⟨x, s, hs⟩

omit [IsAlgClosed k] [IsAffineHom G.X.hom] in
private theorem matrix_power_mem (R : MatrixRepresentation G (Fin n)) (α : G ≅ G)
    (z s : Matrix.GeneralLinearGroup (Fin n) k)
    (hz : ∀ p, z * R.rationalMatrix p * z⁻¹ = R.rationalMatrix (rationalPoints.map α.hom p))
    (p : rationalPoints G) (hs : R.rationalMatrix p * z = s)
    (m : ℕ) (hm : z ^ m = 1) : ∃ t, R.rationalMatrix t = s ^ m := by
  have h : ∀ i : ℕ, ∃ t, R.rationalMatrix t * z ^ i = s ^ i := by
    intro i
    induction i with
    | zero => exact ⟨1, by simp⟩
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨p * rationalPoints.map α.hom t, ?_⟩
      rw [map_mul, ← hz t, pow_succ' z, pow_succ' s, ← ht, ← hs]
      group
  obtain ⟨t, ht⟩ := h m
  exact ⟨t, by simpa only [hm, mul_one] using ht⟩

omit [IsAlgClosed k] [IsAffineHom G.X.hom] in
private theorem power_action (R : MatrixRepresentation G (Fin n)) (τ : G ≅ G)
    (s : Matrix.GeneralLinearGroup (Fin n) k)
    (hτ : ∀ y, R.rationalMatrix (rationalPoints.map τ.hom y) = s * R.rationalMatrix y * s⁻¹)
    (y : rationalPoints G) (i : ℕ) :
    R.rationalMatrix (y ≫ ((fun e : G ≅ G => e ≪≫ τ)^[i] (Iso.refl _)).hom.hom.hom) =
      s ^ i * R.rationalMatrix y * (s ^ i)⁻¹ := by
  induction i with
  | zero =>
    rw [pow_zero, one_mul, inv_one, mul_one]
    change R.rationalMatrix (y ≫ 𝟙 _) = _
    rw [Category.comp_id]
  | succ i ih =>
    rw [Function.iterate_succ_apply', Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc]
    simp only [rationalPoints.map_apply] at hτ
    rw [hτ, ih, pow_succ' s]
    group

private theorem inner_power [CharZero k] [Smooth G.X.hom]
    (R : MatrixRepresentation G (Fin n)) (hR : IsClosedSubgroup R) (τ : G ≅ G)
    (s : Matrix.GeneralLinearGroup (Fin n) k)
    (hτ : ∀ y, R.rationalMatrix (rationalPoints.map τ.hom y) = s * R.rationalMatrix y * s⁻¹)
    (m : ℕ) (t : rationalPoints G) (ht : R.rationalMatrix t = s ^ m) :
    (fun e : G ≅ G => e ≪≫ τ)^[m] (Iso.refl _) = G.innerIso t := by
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ G.X.hom
  have : Mono R.hom.hom := hR.mono_overHom
  apply Iso.ext
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro y
  apply R.rationalMatrix_injective
  rw [power_action R τ s hτ, comp_innerIso_hom, constantPoint_self, map_mul, map_mul,
    map_inv, ht]

end PinnedMatrixCoset

open PinnedMatrixCoset in
theorem pinnedMatrixCoset : PinnedMatrixCosetStatement.{u} := by
  intro k _ _ _ G _ n R hR
  refine ⟨change_representation R hR, ?_⟩
  intro P a z hfin hz s hmem hs
  obtain ⟨m, hm, hzm⟩ := hfin
  obtain ⟨p, hp⟩ := hmem
  have hsz : R.rationalMatrix p * z = s := by rw [hp, inv_mul_cancel_right]
  let τ := adjointAt a.groupIso p
  have hτ : ∀ y, R.rationalMatrix (rationalPoints.map τ.hom y) = s * R.rationalMatrix y * s⁻¹ := by
    intro y
    have he : rationalPoints.map τ.hom y = p * rationalPoints.map a.groupIso.hom y * p⁻¹ := by
      rw [rationalPoints.map_apply, rationalPoints.map_apply]
      dsimp only [τ, adjointAt, Iso.trans_hom]
      rw [Grp.comp_hom_hom, ← Category.assoc,
        comp_innerIso_hom, constantPoint_self]
    rw [he, map_mul, map_mul, map_inv, ← hz, ← hsz]
    group
  obtain ⟨t, ht⟩ := matrix_power_mem R a.groupIso z s hz p hsz m hzm
  have : Mono R.hom.hom := hR.mono_overHom
  have hfix : rationalPoints.mapEquiv τ t = t := by
    apply R.rationalMatrix_injective
    change R.rationalMatrix (rationalPoints.map τ.hom t) = _
    rw [hτ, ht, ← pow_succ', pow_succ, mul_inv_cancel_right]
  have hss : Module.End.IsSemisimple (Matrix.toLin' (R.rationalMatrix t).val) := by
    rw [ht, Units.val_pow_eq_pow_val, Matrix.toLin'_pow]
    exact hs.pow m
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨B, T, i, j, hBT, b, d, hi, hj⟩ := twistedStableBorelPair k G P.isConnectedReductive
    τ m hm t (inner_power R hR τ s hτ m t ht) (change_representation R hR t hss) hfix
  obtain ⟨x, r, hr⟩ := torus_of_pair P a p i j hBT b d hi hj
  refine ⟨x⁻¹, r, ?_⟩
  rw [hr, map_mul, map_mul, map_inv, ← hz, ← hsz]
  group

end Langlands.Endoscopy.MW
