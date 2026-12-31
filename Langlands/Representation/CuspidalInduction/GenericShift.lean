import Langlands.Representation.CuspidalInduction.RootProducts
import Langlands.Representation.CuspidalInduction.WeakShift

/-! For (12.1), displace in a generic refinement of the parabolic
direction. Every opposite root then gains strictly positive depth.
The roots originally of slope zero are allowed in the parabolic. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace Filter Topology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} (Z : P.CentralizerFiltration)

def step (P : ParahoricBuildingData G) (m : cocharacterLattice P.S) : TranslationSpace P.i :=
  (rootAnnihilator P.i).mkQ ((1:ℝ) ⊗ₜ[ℤ] m)

theorem step_form (a : relativeRoots P.i) (m : cocharacterLattice P.S) :
    rootForm P.i a (step P m) = (latticePairing P.S a.val m : ℝ) := by
  change rootForm P.i a (Submodule.Quotient.mk _) = _
  rw [rootForm_mk,eval_tmul,one_mul]

theorem part_retreat (x : P.Apartment) (r : ℝ≥0) (m : cocharacterLattice P.S)
    {t : ℝ} (ht : 0 < t) :
    part P (t • step P m +ᵥ x) r (-m) ≤ Z.moyPrasadPlus x r := by
  refine iSup_le fun a => ?_
  let b : relativeRoots P.i := ⟨a.val,a.property.1⟩
  have e : latticePairing P.S b.val m < 0 := by
    have e : 0 < latticePairing P.S b.val (-m) := a.property.2
    rwa [map_neg,neg_pos] at e
  have h : rootForm P.i b (step P m) < 0 := by
    rw [step_form (P := P)]
    exact_mod_cast e
  let s : ℝ := (r : ℝ) - t * rootForm P.i b (step P m)
  have lt : (r : ℝ) < s := by
    dsimp only [s]
    linarith [mul_neg_of_pos_of_neg ht h]
  let u : ℝ≥0 := ⟨s,r.coe_nonneg.trans lt.le⟩
  have more : r < u := lt
  refine le_trans ?_ ((Z.filtration_le_moyPrasad x b u).trans
    (show Z.moyPrasad x u ≤ Z.moyPrasadPlus x r from le_iSup₂_of_le _ more le_rfl))
  change P.apartment.filtration _ b.val r ≤ P.apartment.filtration x b.val u
  rw [P.apartment.filtration_vadd _ _ b,map_smul,smul_eq_mul]
  exact le_rfl

theorem part_on_side (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i)
    (m : cocharacterLattice P.S) (H : Subgroup (rationalPoints G))
    (hp : positive P.i v ≤ H) (hm : middle P.i v ≤ H)
    (refineSigns : ∀ a : relativeRoots P.i, 0 < latticePairing P.S a.val m →
      0 ≤ rootForm P.i a v) : part P x r m ≤ H := by
  refine iSup_le fun a => ?_
  let b : relativeRoots P.i := ⟨a.val,a.property.1⟩
  apply (P.apartment.filtration_le_rootGroupPoints x a.val (r : ℝ)).trans
  rcases (refineSigns b a.property.2).eq_or_lt with h | h
  · exact (generator P.i (· = 0) v b h.symm).trans (le_sup_right.trans hm)
  exact (generator P.i (0 < ·) v b h).trans hp

variable {Z} (ex : Exchange Z)
    [TopologicalSpace (rationalPoints G)] [TopologicalSpace P.ReducedBuilding]
    (D : DepthGeometry (rationalPoints G) P.ReducedBuilding)
    (weak : ∀ x r, D.J (P.apartmentMap x) r = Z.moyPrasad x r)
    (lim : ∀ x : P.Apartment, ∀ v : TranslationSpace P.i,
      Tendsto (fun t : ℝ => P.apartmentMap (t • v +ᵥ x)) (𝓝[>] 0) (𝓝 (P.apartmentMap x)))

include weak in
theorem strict_chart (x : P.Apartment) (r : ℝ≥0) :
    D.K (P.apartmentMap x) r = Z.moyPrasadPlus x r := by
  ext g
  rw [D.strict,show Z.moyPrasadPlus x r = Levels.strict (Z.moyPrasad x) r from rfl,
    Levels.mem _ (Z.moyPrasad_antitone x)]
  simp only [weak]

include weak lim ex in
theorem Exchange.shift (x : P.Apartment) (r : ℝ≥0) (hr : 0 < r)
    (v : TranslationSpace P.i) (H : Subgroup (rationalPoints G))
    (hp : positive P.i v ≤ H) (hm : middle P.i v ≤ H) :
    D.Shift (P.apartmentMap x) r H := by
  obtain ⟨m,signs⟩ := integral (P := P) v
  obtain ⟨n,gen,_,neg⟩ := signs.generic
  obtain ⟨t,sub,ht⟩ := (((lim x (step P n)).eventually
    (D.weak_small (P.apartmentMap x) hr)).and eventually_mem_nhdsWithin).exists
  let y := t • step P n +ᵥ x
  change D.J (P.apartmentMap y) r ≤ D.J (P.apartmentMap x) r at sub
  rw [weak,weak] at sub
  refine ⟨P.apartmentMap y,?_⟩
  rw [weak,weak,strict_chart D weak]
  intro g hg
  obtain ⟨a,ha,b,hb,c,hc,e⟩ := ex.split y r hr n gen g hg
  exact ⟨a*b,⟨Subgroup.mul_mem _ (sub (part_sub Z _ _ _ ha))
    (sub (Z.image_le_moyPrasad y r hb)),H.mul_mem (part_on_side y r v n H hp hm neg ha)
      (hm (image_middle Z r v hb))⟩,c,part_retreat Z x r n (show 0 < t from ht) hc,e⟩

end CuspidalInduction.RootMotion
