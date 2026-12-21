import Langlands.Endoscopy.TwistedAubert.PairedTrace
import Langlands.Endoscopy.InductionTransport
import Langlands.Representation.Parabolic.InductionFactorMatchingProof
import Langlands.Representation.Induction.SurjectivityProof

/-! # Normalized smooth induction of paired quotients -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.PairedFlag.Actions
open Induction InductionTransport Aubert.General.GroupTransport

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Subgroup G} {θ : G ≃ₜ* G} {χ : SmoothCharacter ℂ P}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ P V}
  {k : ℕ} {W : Fin k → Type v} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {π : ∀ i, Representation ℂ P (W i)} {T : Module.End ℂ V} {A : PairedFlag T W}
  (H : A.Actions ρ π)

/-- The change of variables on a grade is forced by the ambient one. -/
def change (H : A.Actions ρ π) (c : Change θ χ χ ρ ρ) (ht : T = c.value.toLinearMap)
    (i : Fin k) : Change θ χ χ (π i) (π (A.partner i)) where
  carries := c.carries
  character := c.character
  value := A.move i
  intertwines p w := by
    obtain ⟨x,hx,hTx,rfl⟩ := A.lift i w
    have he : T (ρ p x) = ρ (subgroupEquiv θ c.carries p) (T x) := by
      rw [ht]
      exact c.intertwines p x
    have hy := H.stable _ (subgroupEquiv θ c.carries p) _ hTx
    rw [← he] at hy
    rw [← H.quotient i p x hx,← A.compatible i _ (H.stable _ p x hx) hy,
      he,H.quotient _ _ _ hTx,A.compatible i _ hx hTx]

/-- The upper step is a representation, even though the twist need not preserve it. -/
def upper (H : A.Actions ρ π) (i : Fin k) : Subrepresentation ρ where
  toSubmodule := A.F (i.val+1)
  apply_mem_toSubmodule g _ := H.stable _ g _

def restrict (H : A.Actions ρ π) (i : Fin k) :
    (H.upper i).toRepresentation.IntertwiningMap (π i) where
  toLinearMap := (A.p i).comp (A.F (i.val+1)).subtype
  isIntertwining' g := LinearMap.ext fun x => H.quotient i g x x.property

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem restrict_onto (H : A.Actions ρ π) (i : Fin k) : Function.Surjective (H.restrict i) := by
  intro w
  obtain ⟨x,hx,hw⟩ := A.onto i w
  exact ⟨⟨x,hx⟩,hw⟩

variable (χ)

/-- Apply the quotient projection to each value on the upper step. -/
def pointwise (H : A.Actions ρ π) (i : Fin k) :
    (valueSubrep P (twist χ.toMonoidHom ρ) (A.F (i.val+1))).toRepresentation.IntertwiningMap
      (normalizedSmoothInduced P χ (π i)) :=
  (smoothInducedMap P (twistIntertwining χ.toMonoidHom (H.restrict i))).comp
    (valueRestriction P _ (twist χ.toMonoidHom (H.upper i).toRepresentation) (fun _ _ => rfl))

def proj (H : A.Actions ρ π) (i : Fin k) :
    SmoothFunctions P (twist χ.toMonoidHom ρ) →ₗ[ℂ] SmoothFunctions P (twist χ.toMonoidHom (π i)) :=
  (H.pointwise χ i).toLinearMap.exists_extend.choose

theorem proj_apply (H : A.Actions ρ π) (i : Fin k) (f : SmoothFunctions P (twist χ.toMonoidHom ρ))
    (hf : f ∈ valueSubrep P (twist χ.toMonoidHom ρ) (A.F (i.val+1))) :
    H.proj χ i f = H.pointwise χ i ⟨f,hf⟩ :=
  LinearMap.congr_fun (H.pointwise χ i).toLinearMap.exists_extend.choose_spec ⟨f,hf⟩

theorem proj_eval (H : A.Actions ρ π) (i : Fin k) (f : SmoothFunctions P (twist χ.toMonoidHom ρ))
    (hf : f ∈ valueSubrep P (twist χ.toMonoidHom ρ) (A.F (i.val+1))) (x : G) :
    eval _ _ (H.proj χ i f) x = A.p i (eval _ _ f x) := by
  rw [H.proj_apply χ i f hf]
  rfl

variable [T2Space G]
  (hK : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G,
    IsCompact (L : Set G) ∧ L.toSubgroup ≤ K.toSubgroup)
  (hP : IsClosed (P : Set G)) (hρ : IsSmooth ρ)

include hK hP hρ in
theorem proj_onto (H : A.Actions ρ π) (i : Fin k)
    (w : SmoothFunctions P (twist χ.toMonoidHom (π i))) :
    ∃ f ∈ valueSubrep P (twist χ.toMonoidHom ρ) (A.F (i.val+1)), H.proj χ i f = w := by
  have hU := isSmooth_of_injective (FactorMatchingProof.subrepInclusion (H.upper i))
    Subtype.val_injective hρ
  have hW := isSmooth_of_surjective (H.restrict i) (H.restrict_onto i) hU
  obtain ⟨y,rfl⟩ := smoothInductionSurjectivity G hK P hP _ _ _ _
    ((isSmooth_twist_iff χ.toMonoidHom _ χ.isOpen_ker).mpr hU)
    ((isSmooth_twist_iff χ.toMonoidHom _ χ.isOpen_ker).mpr hW)
    (twistIntertwining χ.toMonoidHom (H.restrict i)) (H.restrict_onto i) w
  let j := twistIntertwining χ.toMonoidHom (FactorMatchingProof.subrepInclusion (H.upper i))
  let f := smoothInducedMap P j y
  have hf : f ∈ valueSubrep P (twist χ.toMonoidHom ρ) (A.F (i.val+1)) :=
    fun x => (eval _ _ y x).property
  refine ⟨f,hf,?_⟩
  apply smoothFunctions_ext
  intro x
  rw [H.proj_eval χ i f hf]
  rfl

variable {χ}

/-- Induce the paired flag, with the original permutation and normalized
induction of the quotient changes of variables. -/
def induce (H : A.Actions ρ π) (c : Change θ χ χ ρ ρ) (ht : T = c.value.toLinearMap)
    (hK : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G,
      IsCompact (L : Set G) ∧ L.toSubgroup ≤ K.toSubgroup)
    (hP : IsClosed (P : Set G)) (hρ : IsSmooth ρ) :
    PairedFlag c.pullback.toLinearEquiv.toLinearMap
      (fun i => SmoothFunctions P (twist χ.toMonoidHom (π i))) where
  F a := (valueSubrep P (twist χ.toMonoidHom ρ) (A.F a)).toSubmodule
  mono _ _ h := valueSubrep_mono _ _ (A.mono h)
  first := by rw [A.first,valueSubrep_bot]; rfl
  last := by rw [A.last,valueSubrep_top]; rfl
  p := H.proj χ
  onto := H.proj_onto χ hK hP hρ
  exact i f hf := by
    rw [smoothFunctions_eq_zero_iff]
    exact forall_congr' fun x => by
      rw [H.proj_eval χ i f hf]
      exact A.exact i _ (hf x)
  partner := A.partner
  move i := (H.change c ht i).pullback.toLinearEquiv
  compatible i f hf htf := by
    apply smoothFunctions_ext
    intro g
    rw [H.proj_eval χ _ _ htf]
    change A.p (A.partner i) (c.value (eval _ _ f (θ.symm g))) =
      A.move i (eval _ _ (H.proj χ i f) (θ.symm g))
    rw [H.proj_eval χ _ _ hf]
    have he : c.value (eval _ _ f (θ.symm g)) = T (eval _ _ f (θ.symm g)) :=
      LinearMap.congr_fun ht.symm _
    rw [he]
    apply A.compatible i _ (hf _)
    rw [← he]
    exact htf g

theorem induce_actions (H : A.Actions ρ π) (c : Change θ χ χ ρ ρ) (ht : T = c.value.toLinearMap)
    (hK : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G,
      IsCompact (L : Set G) ∧ L.toSubgroup ≤ K.toSubgroup)
    (hP : IsClosed (P : Set G)) (hρ : IsSmooth ρ) :
    (H.induce c ht hK hP hρ).Actions (normalizedSmoothInduced P χ ρ)
      (fun i => normalizedSmoothInduced P χ (π i)) where
  stable a g f hf := (valueSubrep P (twist χ.toMonoidHom ρ) (A.F a)).apply_mem_toSubmodule g hf
  twice a g f hf := by
    intro x
    let y := eval _ _ f (θ.symm (θ.symm x * g))
    have h : T (ρ 1 (T y)) ∈ A.F a := H.twice a 1 y (hf _)
    rw [map_one,Module.End.one_apply] at h
    have he (v : V) : T v = c.value v := LinearMap.congr_fun ht v
    rw [he,he] at h
    exact h
  quotient i g f hf := by
    have hg := (valueSubrep P (twist χ.toMonoidHom ρ) (A.F (i.val+1))).apply_mem_toSubmodule g hf
    change H.proj χ i (smoothInduced P (twist χ.toMonoidHom ρ) g f) =
      normalizedSmoothInduced P χ (π i) g (H.proj χ i f)
    rw [H.proj_apply χ _ f hf,H.proj_apply χ _ _ hg]
    exact (H.pointwise χ i).isIntertwining _ _ g ⟨f,hf⟩

end Langlands.Endoscopy.TwistedAubert.PairedFlag.Actions
