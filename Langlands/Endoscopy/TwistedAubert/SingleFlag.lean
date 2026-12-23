import Langlands.Endoscopy.TwistedAubert.WeylTrace
import Langlands.Endoscopy.TwistedAubert.CellPartners
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof

/-! # A twisted comparison with a single Weyl cell -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric
universe u v
variable {G : Type u} [Group G] {R S : Rep.{v} ℂ G} {T : Module.End ℂ R} {U : Module.End ℂ S}

/-- The two-step chain from zero to the whole representation. -/
abbrev StableSeries.single (R : Rep.{v} ℂ G) (T : Module.End ℂ R) : StableSeries R T where
  length := 1
  series := LengthTwo.oneStep R.ρ
  stable := by
    intro i x hx
    fin_cases i
    · change x ∈ (⊥ : Submodule ℂ R) at hx
      change T x ∈ (⊥ : Submodule ℂ R)
      rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
      exact Submodule.zero_mem _
    · exact Submodule.mem_top

def StableSeries.singleEquiv (R : Rep.{v} ℂ G) (T : Module.End ℂ R) :
    R.ρ.Equiv ((StableSeries.single R T).piece 0).ρ :=
  (IrreducibleMultiplicityProof.oneStepGradedEquiv R).symm

theorem StableSeries.single_apply (x : R) :
    singleEquiv R T (T x) = (single R T).op 0 (singleEquiv R T x) := rfl

/-- A twisted equivalence is sufficient for a matching of stable graded factors. -/
theorem CommonFactors.of_equiv (e : R.ρ.Equiv S.ρ) (h : ∀ x, e (T x) = U (e x)) :
    CommonFactors R T S U := by
  let a := StableSeries.singleEquiv R T
  let b := StableSeries.singleEquiv S U
  let f := (a.symm.trans e).trans b
  refine ⟨StableSeries.single R T,StableSeries.single S U,⟨⟨Equiv.refl _,?_,?_⟩⟩⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact f
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    change f.toLinearEquiv ((StableSeries.single R T).op 0
      (f.toLinearEquiv.symm (f.toLinearEquiv x))) = _
    rw [LinearEquiv.symm_apply_apply]
    obtain ⟨z,rfl⟩ := a.surjective x
    change b.toLinearEquiv (e (a.toLinearEquiv.symm
        ((StableSeries.single R T).op 0 (StableSeries.singleEquiv R T z)))) =
      (StableSeries.single S U).op 0
        (b.toLinearEquiv (e (a.toLinearEquiv.symm (a.toLinearEquiv z))))
    rw [← StableSeries.single_apply]
    change b.toLinearEquiv (e (a.toLinearEquiv.symm (a.toLinearEquiv (T z)))) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]
    exact StableSeries.single_apply _

namespace WeylFlag
variable {n : ℕ} {B C : BlockShape n} (hC : C.length = 1)

include hC in
theorem full : blockWeyl C = ⊤ := by
  refine top_unique fun w _ a => ?_
  apply Fin.ext
  have hx := (blockIndex C (w a)).isLt
  have hy := (blockIndex C a).isLt
  omega

include hC in
theorem coset (w v : Equiv.Perm (Fin n)) :
    DoubleCoset.mk (blockWeyl C) (blockWeyl B) w =
    DoubleCoset.mk (blockWeyl C) (blockWeyl B) v := by
  apply DoubleCoset.eq.mpr
  refine ⟨v*w⁻¹,?_,1,one_mem _,?_⟩
  · rw [full hC]
    exact Subgroup.mem_top _
  · group

/-- All source cells map to a single double coset for the full target parabolic. -/
def indexOne (B : BlockShape n) (hC : C.length = 1) : Fin 1 ≃ MinimalRepresentatives B C :=
  let f := Equiv.ofBijective _ (weylDoubleCoset_bijective B C)
  { toFun := fun _ => f.symm (DoubleCoset.mk (blockWeyl C) (blockWeyl B) 1)
    invFun := fun _ => 0
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun w => by
      apply f.injective
      rw [f.apply_symm_apply]
      exact coset hC _ _ }

variable (e : R.ρ.Equiv S.ρ) (u : S ≃ₗ[ℂ] S) (he : ∀ x, e (T x) = u (e x))

include he in
def singleFlag : PairedFlag T (fun _ : Fin 1 => ↥S) where
  F := fun j => if j = 0 then ⊥ else ⊤
  mono := by
    intro i j hij
    clear hC
    dsimp only
    split_ifs <;> first | exact bot_le | exact le_top | omega
  first := rfl
  last := rfl
  p := fun _ => e.toLinearEquiv.toLinearMap
  onto := fun _ y => ⟨e.symm y,Submodule.mem_top,e.toLinearEquiv.apply_symm_apply y⟩
  exact := by
    intro i x _
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact e.toLinearEquiv.map_eq_zero_iff.trans (Submodule.mem_bot ℂ).symm
  partner := Equiv.refl _
  move := fun _ => u
  compatible := fun _ x _ _ => he x

include he in
theorem singleActions : (singleFlag e u he).Actions R.ρ (fun _ => S.ρ) where
  stable := by
    intro j g x hx
    by_cases hj : j = 0
    · subst j
      change x ∈ (⊥ : Submodule ℂ R) at hx
      rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
      exact Submodule.zero_mem _
    · simp [singleFlag,hj]
  twice := by
    intro j g x hx
    by_cases hj : j = 0
    · subst j
      change x ∈ (⊥ : Submodule ℂ R) at hx
      rw [(Submodule.mem_bot ℂ).mp hx, map_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    · simp [singleFlag,hj]
  quotient := fun _ g x _ =>
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x

include he hC in
def single (B : BlockShape n) (u₀ : Equiv.Perm (Fin n)) :
    WeylFlag R T S u.toLinearMap B C u₀ where
  length := 1
  piece := fun _ => S
  flag := singleFlag e u he
  actions := singleActions e u he
  index := indexOne B hC
  exchange := fun _ => coset hC _ _
  proper := fun _ hn => (hn (by simp [whole,full hC])).elim
  fixed := fun _ _ => CommonFactors.of_equiv (Representation.Equiv.refl S.ρ) (fun _ => rfl)

end WeylFlag
end Langlands.Endoscopy.TwistedAubert
