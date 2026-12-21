import Langlands.Endoscopy.Weighted.OrbitCoordinates
import Langlands.GroupScheme.Rational.PositiveWeightLift
import Langlands.GroupScheme.Torus.WeightDecomposition

/-! # Triangular lifting of a graded Lie orbit -/

noncomputable section
universe u

namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (j : H ⟶ G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)

namespace Orbit

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] [Smooth H.X.hom] in
private theorem action_eq (u : rationalPoints H) (x : Space G) :
    rationalPoints.map j u • x = adjoint G k (AffineWeil.sectionsCoeffEquiv k H u ≫ j.hom.hom) x := by
  rw [← AffineWeil.sectionsCoeffEquiv_target]
  rfl

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] [Smooth H.X.hom] in
private theorem action_add (u : rationalPoints H) (x y : Space G) :
    rationalPoints.map j u • (x + y) = rationalPoints.map j u • x + rationalPoints.map j u • y :=
  map_add (adjoint G k (AffineWeil.sectionsCoeffEquiv k G (rationalPoints.map j u))) x y

omit [LocallyOfFiniteType G.X.hom] [Smooth H.X.hom] in
private theorem eval_one {n : ℕ} (c : Lie.FiniteCoordinates G n) (X : Space G) (i : Fin n) :
    Lie.pointCoordinates H (1 : Lie.AffinePoints H k) (coord j c X i) =
      c.equiv (CommAlgCat.of (CommRingCat.of k) k) X i := by
  rw [eval_coord_base, MonObj.one_comp, map_one, Module.End.one_apply]

omit [LocallyOfFiniteType G.X.hom] in
private theorem equiv_sub {n : ℕ} (c : Lie.FiniteCoordinates G n) (x y : Space G) (i : Fin n) :
    c.equiv (CommAlgCat.of (CommRingCat.of k) k) (x - y) i =
      c.equiv (CommAlgCat.of (CommRingCat.of k) k) x i -
        c.equiv (CommAlgCat.of (CommRingCat.of k) k) y i := by
  let f : Space G ≃ₗ[k] (Fin n → k) := c.equiv (CommAlgCat.of (CommRingCat.of k) k)
  exact congrFun (f.toLinearMap.map_sub x y) i

/-- A homogeneous tangent lifts to a contracting point with the specified
first-order action on each pure weight and trivial action on the associated graded. -/
theorem exists_lift {r : ℤ} (hr : 0 < r) {z : Space H}
    (hz : z ∈ weightSpace χ (Gm.powerHom _ r)) :
    ∃ u ∈ (Dynamic.unipotent χ).rationalPoints,
      (∀ (d : ℤ) (X : Space G), X ∈ weightSpace (χ ≫ j) (Gm.powerHom _ d) →
        rationalPoints.map j u • X - X - ⁅Lie.targetMapLinear j k z, X⁆ ∈
          weightsFrom (χ ≫ j) (d + r + 1)) ∧
      (∀ (N : ℤ) (y : Space G), y ∈ weightsFrom (χ ≫ j) N →
        rationalPoints.map j u • y - y ∈ weightsFrom (χ ≫ j) (N + 1)) := by
  let c := Lie.finiteCoordinates G
  let q := c.homogeneousBasis isSplitTorus_gm (AutomorphicAction.conjugation j) χ
  have hz' : z ∈ weightSpace χ (Gm.powerHom _ r.toNat) := by
    rwa [Int.toNat_of_nonneg hr.le]
  obtain ⟨p, hlow, ht⟩ := TorusActionCoordinates.exists_point_of_positive_weight χ
    (show 0 < r.toNat by omega) hz'
  have hu := TorusActionCoordinates.mem_unipotent_of_nonpositive χ
    (y := p) (fun m hm => hlow m (by omega))
  let u := (AffineWeil.sectionsCoeffEquiv k H).symm p
  have he : AffineWeil.sectionsCoeffEquiv k H u = p := MulEquiv.apply_symm_apply _ _
  refine ⟨u, (Dynamic.unipotent χ).comp_mem (ringTestSelfIso k).inv hu, ?_, ?_⟩
  · intro d X hx
    apply mem_of_coord j c χ q
    intro i m hm h
    have hh := ht (m - d) (by omega) _ (eigen_coord j c χ q hx i hm)
    rw [eval_coord_base, eval_one, snd_coord] at hh
    rw [action_eq, he, equiv_sub, equiv_sub, hh]
    abel
  · intro N y hy
    let a := adjoint G k (p ≫ j.hom.hom) - LinearMap.id
    have hle : weightsFrom (χ ≫ j) N ≤ (weightsFrom (χ ≫ j) (N + 1)).comap a := by
      refine iSup_le fun d => iSup_le fun hd X hx => ?_
      change adjoint G k (p ≫ j.hom.hom) X - X ∈ weightsFrom (χ ≫ j) (N + 1)
      apply mem_of_coord j c χ q
      intro i m hm h
      have hh := hlow (m - d) (by omega) _ (eigen_coord j c χ q hx i hm)
      rw [eval_coord_base, eval_one] at hh
      rw [equiv_sub, hh, sub_self]
    rw [action_eq, he]
    exact hle hy

variable (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

private theorem independent : iSupIndep (fun m : ℤ => weightSpace ν (Gm.powerHom _ m)) := by
  classical
  exact (isInternal_weightSpace_of_isSplitTorus k G _ isSplitTorus_gm ν).submodule_iSupIndep.comp
    (Gm.powerHom_injective k)

private theorem bounded : ∃ B : ℤ, ∀ n : ℤ, B < n → weightsFrom ν n = ⊥ := by
  let _ : _root_.IsNoetherian k (Space G) :=
    isNoetherian_of_isNoetherianRing_of_finite k (Space G)
  have hf : {m : ℤ | weightSpace ν (Gm.powerHom _ m) ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep (independent ν)
  obtain ⟨B, hB⟩ := hf.bddAbove
  refine ⟨B, fun n hn => eq_bot_iff.mpr (iSup_le fun m => iSup_le fun hm => ?_)⟩
  by_contra h
  exact (not_le.mpr (hn.trans_le hm)) (hB (fun e => h e.le))

/-- A graded subspace splits the first component off every filtration step. -/
theorem split_first {M : Type u} [AddCommGroup M] [Module k M]
    {W : ℤ → Submodule k M} (hind : iSupIndep W) (V : Submodule k M)
    (hgraded : V ≤ ⨆ m : ℤ, V ⊓ W m) (N : ℤ) :
    V ⊓ (⨆ m : ℤ, ⨆ (_ : N ≤ m), W m) ≤
      (V ⊓ W N) ⊔ (⨆ m : ℤ, ⨆ (_ : N + 1 ≤ m), W m) := by
  let F := fun n : ℤ => ⨆ m : ℤ, ⨆ (_ : n ≤ m), W m
  let L := ⨆ m : ℤ, ⨆ (_ : m < N), W m
  let T := (V ⊓ W N) ⊔ F (N + 1)
  have hV : V ≤ L ⊔ T := by
    refine hgraded.trans (iSup_le fun m => ?_)
    rcases lt_trichotomy m N with h | rfl | h
    · exact le_sup_of_le_left (inf_le_right.trans (le_iSup_of_le m (le_iSup_of_le h le_rfl)))
    · exact le_sup_of_le_right le_sup_left
    · exact le_sup_of_le_right (le_sup_of_le_right (inf_le_right.trans
        (le_iSup_of_le m (le_iSup_of_le (show N + 1 ≤ m by omega) le_rfl))))
  have hT : T ≤ F N := by
    exact sup_le (inf_le_right.trans (le_iSup_of_le N (le_iSup_of_le le_rfl le_rfl)))
      (iSup_le fun m => iSup_le fun h => le_iSup_of_le m
        (le_iSup_of_le (show N ≤ m by omega) le_rfl))
  have hd : Disjoint L (F N) :=
    hind.disjoint_biSup_biSup (s := Set.Iio N) (t := Set.Ici N)
      (Set.disjoint_left.mpr fun _ h1 h2 => (Set.mem_Iio.mp h1).not_ge (Set.mem_Ici.mp h2))
  intro y hy
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hV hy.1)
  have ha' : a ∈ F N := by
    rw [← add_sub_cancel_right a b, hab]
    exact Submodule.sub_mem _ hy.2 (hT hb)
  rw [Submodule.disjoint_def.mp hd a ha ha', zero_add] at hab
  exact hab ▸ hb

end Orbit

open Orbit

/-- Correct one homogeneous component at a time by a rational contracting point. -/
theorem triangularOrbit : TriangularOrbitStatement.{u} := by
  intro k _ G H _ _ _ _ j χ V X d hX hx hstable hdiff
  obtain ⟨B, hB⟩ := Orbit.bounded (χ ≫ j)
  suffices h : ∀ (n : ℕ) (i : ℤ), 0 < i → B < d + i + n →
      ∀ y ∈ V ⊓ weightsFrom (χ ≫ j) (d + i),
        ∃ u ∈ (Dynamic.unipotent χ).rationalPoints, rationalPoints.map j u • X = X + y by
    exact h (B - d).toNat 1 (by decide) (by omega)
  intro n
  induction n with
  | zero =>
    intro i _ hi y hy
    have hy0 : y ∈ weightsFrom (χ ≫ j) (d + i) := hy.2
    rw [hB _ (by omega), Submodule.mem_bot] at hy0
    exact ⟨1, Subgroup.one_mem _, by rw [map_one, one_smul, hy0, add_zero]⟩
  | succ n ih =>
    intro i hi hB' y hy
    obtain ⟨z, hz, hrem⟩ := hdiff i hi y hy
    obtain ⟨u, hu, hlift, htri⟩ := exists_lift j χ hi (z := -z) (Submodule.neg_mem _ hz)
    let y' := rationalPoints.map j u • (X + y) - X
    have hy' : y' ∈ V ⊓ weightsFrom (χ ≫ j) (d + (i + 1)) := by
      refine ⟨V.sub_mem (hstable u _ (V.add_mem hX hy.1)) hX, ?_⟩
      have hx' := hlift d X hx
      rw [map_neg, neg_lie] at hx'
      have hy'' := htri (d + i) y hy.2
      change y' ∈ weightsFrom (χ ≫ j) (d + (i + 1))
      rw [← add_assoc]
      convert Submodule.add_mem _ (Submodule.add_mem _ hx' hy'') hrem using 1
      dsimp only [y']
      rw [action_add]
      abel
    obtain ⟨v, hv, he⟩ := ih (i + 1) (by omega) (by omega) y' hy'
    refine ⟨u⁻¹ * v, Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hv, ?_⟩
    rw [map_mul, map_inv, mul_smul, he, show X + y' = rationalPoints.map j u • (X + y) by
      dsimp only [y']; abel, inv_smul_smul]

/-- Weight two and exact surjectivity on a graded subspace suffice. -/
theorem triangularOrbit_of_graded (V : Submodule k (Space G)) (X : Space G)
    (hX : X ∈ V) (hx : X ∈ weightSpace (χ ≫ j) (Gm.powerHom _ 2))
    (hstable : ∀ u : rationalPoints H, ∀ x ∈ V, rationalPoints.map j u • x ∈ V)
    (hgraded : V ≤ ⨆ m : ℤ, V ⊓ weightSpace (χ ≫ j) (Gm.powerHom _ m))
    (hdiff : ∀ i : ℤ, 1 ≤ i → ∀ y ∈ V ⊓ weightSpace (χ ≫ j) (Gm.powerHom _ (i + 2)),
      ∃ z ∈ weightSpace χ (Gm.powerHom _ i), ⁅Lie.targetMapLinear j k z, X⁆ = y) :
    ∀ y ∈ V ⊓ weightsFrom (χ ≫ j) 3,
      ∃ u ∈ (Dynamic.unipotent χ).rationalPoints, rationalPoints.map j u • X = X + y := by
  refine triangularOrbit k G H j χ V X 2 hX hx hstable ?_
  intro i hi y hy
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (split_first (Orbit.independent (χ ≫ j)) V hgraded (2 + i) hy)
  rw [add_comm 2 i] at ha
  obtain ⟨z, hz, he⟩ := hdiff i (by omega) a ha
  exact ⟨z, hz, by rw [he, ← hab, add_sub_cancel_left]; exact hb⟩

end Langlands.Endoscopy.Weighted.RationalLie
