import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.Endoscopy.Weighted.LinkedRootDescent
import Langlands.Endoscopy.Weighted.TransverseDiscriminant

/-! # Galois stability of the two isolated root lines -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open RationalLie GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

section Split
variable {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] {p : SplitPinning H} {D : BasedDatum}
    (L : LeviCoordinates p D Set.univ) {ξ : lieKernel p.torus.toGrp k} {Z : ToralPoint D k}

/-- A nonzero root value attained only once cuts out exactly its weight space. -/
theorem LeviCoordinates.root_eigenspace (ht : IsToralTangent ξ (L.coordinates Z))
    {i : D.I} (hn : Z (D.datum.root i) ≠ 0)
    (hu : ∀ j, Z (D.datum.root j) = Z (D.datum.root i) → j = i) :
    (LieAlgebra.ad k _ (toralVector p ξ)).eigenspace (Z (D.datum.root i)) =
      weightSpace p.inclusion (L.weight (D.datum.root i)) := by
  classical
  let := p.isConnectedReductive.smooth
  let A := LieAlgebra.ad k _ (toralVector p ξ)
  let W := weightSpace p.inclusion
  let d := Z (D.datum.root i)
  let α := L.weight (D.datum.root i)
  have he (χ : characterLattice p.torus) : W χ ≤ A.eigenspace (L.coordinates Z (toralLinear k χ)) := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff, ht]
    exact GeometricLie.toral_bracket H p ξ χ v hv
  have hle : W α ≤ A.eigenspace d := by
    simpa only [α, d, L.coordinates_apply] using he α
  refine le_antisymm ?_ hle
  let U := {e : k | e ≠ d}
  let V := ⨆ e ∈ U, A.eigenspace e
  have hd : Disjoint (A.eigenspace d) V :=
    (Module.End.eigenspaces_iSupIndep A).disjoint_biSup (show d ∉ U from fun h => h rfl)
  have htop : W α ⊔ V = ⊤ := by
    have hi := isInternal_weightSpace_of_isSplitTorus k H p.torus p.isSplitTorus p.inclusion
    rw [eq_top_iff, ← hi.submodule_iSup_eq_top]
    refine iSup_le fun χ => ?_
    by_cases hb : W χ = ⊥
    · change W χ ≤ _
      rw [hb]
      exact bot_le
    by_cases ha : χ = α
    · subst χ
      exact le_sup_left
    have hχ : L.coordinates Z (toralLinear k χ) ∈ U := by
      intro h
      by_cases hz : χ = 0
      · subst χ
        exact hn (by simpa [toralLinear, d] using h.symm)
      obtain ⟨j, rfl⟩ := p.isRootDatum.2.1 ▸ (show χ ∈ roots p.inclusion from ⟨hz, hb⟩)
      rw [← L.root, L.coordinates_apply] at h
      exact ha (by rw [← L.root, hu _ h])
    refine (he χ).trans (le_trans ?_ le_sup_right)
    exact le_iSup₂_of_le _ hχ le_rfl
  intro v hv
  have hv' : v ∈ W α ⊔ V := by rw [htop]; exact Submodule.mem_top
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv'
  have hy' : y ∈ A.eigenspace d := (A.eigenspace d).add_mem_iff_right (hle hx) |>.mp hv
  rw [Submodule.disjoint_def.mp hd y hy' hy, add_zero]
  exact hx

end Split

section Local
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum} {S : Set D.I} {i : D.I}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

/-- When the Levi roots are units as well, each of the two exceptional root
values has multiplicity one among all roots. -/
theorem ToralPoint.Transverse.isolated {Z : ToralPoint D K} (ht : Transverse F Z S i)
    (hS : ∀ j ∈ S, ν (Z (D.datum.root j)) = 0) (h₂ : (2 : K) ≠ 0) :
    (∀ j, Z (D.datum.root j) = Z (D.datum.root i) → j = i) ∧
    (∀ j, Z (D.datum.root j) = -Z (D.datum.root i) → j = D.datum.reflectionPerm i i) := by
  have hn : Z (D.datum.root i) ≠ 0 := by
    intro h
    have he := ht.simple
    rw [h, AddValuation.map_zero] at he
    exact WithTop.top_ne_coe (a := (1 : ℝ)) he
  have hne : Z (D.datum.root i) ≠ -Z (D.datum.root i) := by
    intro h
    exact mul_ne_zero h₂ hn (by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact h.symm)
  have h' (j : D.I) (hj : ν (Z (D.datum.root j)) = 1) :
      j = i ∨ j = D.datum.reflectionPerm i i := by
    have hz : ν (Z (D.datum.root j)) ≠ 0 := hj ▸ one_ne_zero
    by_cases h : j = i
    · exact Or.inl h
    exact Or.inr (Classical.byContradiction fun h' => hz (ht.unit j (fun m => hz (hS j m)) h h'))
  constructor
  · intro j hj
    rcases h' j (by rw [hj, ht.simple]) with h | h
    · exact h
    rw [h, D.datum.root_reflectionPerm, D.datum.reflection_apply_self, map_neg] at hj
    exact (hne hj.symm).elim
  · intro j hj
    rcases h' j (by rw [hj, AddValuation.map_neg, ht.simple]) with h | h
    · exact (hne (h ▸ hj)).elim
    exact h

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation on the geometric Lie algebra, with its bracket. -/
def GeometricLie.conjugateLie [LocallyOfFiniteType G.X.hom] (g : Points K G) :
    Additive (lieKernel G K) ≃ₗ⁅K⁆ Additive (lieKernel G K) where
  toFun := adjoint G K g
  invFun := adjoint G K g⁻¹
  left_inv x := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply]
  right_inv x := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]
  map_add' := map_add _
  map_smul' := map_smul _
  map_lie' := fun {x y} => Lie.adjoint_lie K g x y

variable {H : GroupScheme (Spec (CommRingCat.of (SeparableClosure F)))} [IsAffineHom H.X.hom]
    {p : SplitPinning H} (L : LeviCoordinates p D Set.univ)
    {ξ : lieKernel p.torus.toGrp (SeparableClosure F)} {Z : ToralPoint D (SeparableClosure F)}
    (E : Additive (lieKernel H (SeparableClosure F)) ≃ₗ⁅SeparableClosure F⁆
      Additive (lieKernel G (SeparableClosure F)))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The equivalence transporting the toral vector need not be Galois equivariant.
The transported eigenspace is stable because both the vector and the eigenvalue
are rational. -/
theorem LeviCoordinates.galois_rootLine (ht : IsToralTangent ξ (L.coordinates Z))
    {z : Space G} (hz : E (toralVector p ξ) = (extend K G z).val)
    {d : F} (hd : algebraMap F K d = Z (D.datum.root i)) (hn : Z (D.datum.root i) ≠ 0)
    (hu : ∀ j, Z (D.datum.root j) = Z (D.datum.root i) → j = i)
    {x : Additive (lieKernel H K)} (hx : x ∈ weightSpace p.inclusion (L.weight (D.datum.root i)))
    (σ : K ≃ₐ[F] K) : ∃ c : K, σ • E x = c • E x := by
  by_cases h0 : x = 0
  · refine ⟨0, ?_⟩
    rw [h0, map_zero, zero_smul]
    exact map_zero (lieKernelMapLinear G σ.toAlgHom)
  let W := weightSpace p.inclusion (L.weight (D.datum.root i))
  have hm (v : Additive (lieKernel H K)) :
      v ∈ W ↔ ⁅(extend K G z).val, E v⁆ = algebraMap F K d • E v := by
    unfold W
    rw [← L.root_eigenspace ht hn hu, Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply,
      ← hz, ← E.map_lie, ← map_smul, hd]
    exact (EquivLike.injective E).eq_iff.symm
  have he := congrArg (lieKernelMapLinear G σ.toAlgHom) ((hm x).mp hx)
  have hf : lieKernelMapLinear G σ.toAlgHom (extend K G z).val = (extend K G z).val :=
    (extend K G z).property σ
  rw [Lie.lieKernelMapLinear_lie, hf, map_smulₛₗ] at he
  change ⁅_, σ • E x⁆ = σ (algebraMap F K d) • (σ • E x) at he
  rw [σ.commutes] at he
  have hw : E.symm (σ • E x) ∈ W := (hm _).mpr (by rw [E.apply_symm_apply]; exact he)
  have hr : Module.finrank K W = 1 := by
    obtain ⟨a, ha⟩ := L.index.surjective ⟨i, Set.mem_univ _⟩
    have he' := L.root a
    rw [ha] at he'
    unfold W
    rw [show L.weight (D.datum.root i) = _ from he']
    exact finrank_pinnedRootWeightSpace p a
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨x, hx⟩ : W)
    (fun h => h0 (congrArg Subtype.val h))).mp hr ⟨_, hw⟩
  have hc' : c • x = E.symm (σ • E x) := congrArg Subtype.val hc
  refine ⟨c, ?_⟩
  rw [← map_smul E c, hc', E.apply_symm_apply]

theorem GeometricLie.LinkedLines.of_transverse
    {B : IntegralModel ↥𝒪[F] F G} (ht : ToralPoint.Transverse F Z S i)
    (hS : ∀ j ∈ S, ν (Z (D.datum.root j)) = 0) (h₂ : (2 : K) ≠ 0)
    (hξ : IsToralTangent ξ (L.coordinates Z)) {z : Space G}
    (hz : E (toralVector p ξ) = (extend K G z).val)
    {d : F} (hd : algebraMap F K d = Z (D.datum.root i))
    {x y : Additive (lieKernel H K)} (hx : x ∈ weightSpace p.inclusion (L.weight (D.datum.root i)))
    (hy : y ∈ weightSpace p.inclusion (-L.weight (D.datum.root i)))
    (hp : LocalModel.Primitive B (E x)) (hn : x ≠ 0) (he : ⁅⁅x, y⁆, x⁆ = x + x) :
    LinkedLines B (E x) (E y) := by
  obtain ⟨hu, hv⟩ := ht.isolated hS h₂
  have h0 : Z (D.datum.root i) ≠ 0 := by
    intro h
    have h' := ht.simple
    rw [h, AddValuation.map_zero] at h'
    exact WithTop.top_ne_coe (a := (1 : ℝ)) h'
  refine ⟨hp, fun h => hn (E.injective (h.trans (map_zero E).symm)), ?_,
    L.galois_rootLine E hξ hz hd h0 hu hx, ?_⟩
  · rw [← E.map_lie, ← E.map_lie, he, map_add]
  · have hop : D.datum.root (D.datum.reflectionPerm i i) = -D.datum.root i :=
      D.datum.root_eq_neg_iff.mpr rfl
    apply L.galois_rootLine E hξ hz (i := D.datum.reflectionPerm i i) (d := -d)
    · rw [map_neg, hd, hop, map_neg]
    · rw [hop, map_neg]
      exact neg_ne_zero.mpr h0
    · rw [hop, map_neg]
      exact hv
    · rw [hop, map_neg]
      exact hy

end Local
end Langlands.Endoscopy.Weighted
