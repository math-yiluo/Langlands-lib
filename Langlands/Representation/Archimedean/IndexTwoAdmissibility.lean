import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RepresentationTheory.Coinduced

/-! # Admissibility on an open subgroup of index two -/

noncomputable section

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

section Coinduction

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {K L : Subgroup G} (hle : K ≤ L) (ρ : Representation ℂ K V)

local notation "ι" => Subgroup.inclusion hle
local notation "F" => Representation.coindV (Subgroup.inclusion hle) ρ

private theorem mul_mem_iff_of_mem_left (k : K) (g : G) : k.val * g ∈ K ↔ g ∈ K :=
  ⟨fun h => by simpa using K.mul_mem (K.inv_mem k.property) h, K.mul_mem k.property⟩

private def coinducedEvalEquiv (a : L) (ha : (a : G) ∉ K)
    (hcoset : ∀ g : L, (g : G) ∉ K → (g : G) * (a : G)⁻¹ ∈ K) : F ≃ₗ[ℂ] V × V := by
  let ev : F →ₗ[ℂ] V × V :=
    { toFun := fun f => (f.val 1, f.val a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro f₁ f₂ h
    change (f₁.val 1, f₁.val a) = (f₂.val 1, f₂.val a) at h
    apply Subtype.ext
    funext g
    by_cases hg : (g : G) ∈ K
    · let k : K := ⟨g, hg⟩
      have hkg : ι k * 1 = g := by apply Subtype.ext; simp [k]
      have h₁ : f₁.val 1 = f₂.val 1 := congrArg Prod.fst h
      rw [← hkg, f₁.property k 1, f₂.property k 1, h₁]
    · let k : K := ⟨(g : G) * (a : G)⁻¹, hcoset g hg⟩
      have hkg : ι k * a = g := by apply Subtype.ext; simp [k]
      have ha' : f₁.val a = f₂.val a := congrArg Prod.snd h
      rw [← hkg, f₁.property k a, f₂.property k a, ha']
  · rintro ⟨x, y⟩
    classical
    let f : L → V := fun g =>
      if hg : (g : G) ∈ K then ρ ⟨g, hg⟩ x
      else ρ ⟨(g : G) * (a : G)⁻¹, hcoset g hg⟩ y
    have hf : f ∈ F := by
      intro k g
      by_cases hg : (g : G) ∈ K
      · have hk : ((ι k * g : L) : G) ∈ K := K.mul_mem k.property hg
        have heq : (⟨((ι k * g : L) : G), hk⟩ : K) = k * ⟨g, hg⟩ := rfl
        simp only [f, dite_eq_left hg, dite_eq_left hk, heq, map_mul, Module.End.mul_apply]
      · have hk : ((ι k * g : L) : G) ∉ K := fun h =>
          hg ((mul_mem_iff_of_mem_left k g.val).mp h)
        have heq : (⟨((ι k * g : L) : G) * (a : G)⁻¹, hcoset (ι k * g) hk⟩ : K) =
            k * ⟨(g : G) * (a : G)⁻¹, hcoset g hg⟩ := by
          apply Subtype.ext
          exact mul_assoc _ _ _
        simp only [f, dite_eq_right hg, dite_eq_right hk, heq, map_mul, Module.End.mul_apply]
    refine ⟨⟨f, hf⟩, ?_⟩
    change (f 1, f a) = (x, y)
    have h₁ : ((1 : L) : G) ∈ K := K.one_mem
    have heq : (⟨(a : G) * (a : G)⁻¹, hcoset a ha⟩ : K) = 1 := by
      apply Subtype.ext
      exact mul_inv_cancel _
    simp only [f, dite_eq_left h₁, dite_eq_right ha, heq,
      show (⟨((1 : L) : G), h₁⟩ : K) = 1 from rfl, map_one, Module.End.one_apply]

private theorem coinducedEvalEquiv_apply (a : L) (ha : (a : G) ∉ K)
    (hcoset : ∀ g : L, (g : G) ∉ K → (g : G) * (a : G)⁻¹ ∈ K) (f : F) :
    coinducedEvalEquiv hle ρ a ha hcoset f = (f.val 1, f.val a) := rfl

private theorem continuous_coinducedValue
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V]
    (hopen : IsOpen {g : L | (g : G) ∈ K}) (hρ : ∀ x : V, Continuous fun k : K => ρ k x)
    (f : F) : Continuous f.val := by
  rw [continuous_iff_continuousAt]
  intro g
  let s : Set L := {l | (l : G) * (g : G)⁻¹ ∈ K}
  have hs : IsOpen s := hopen.preimage
    (show Continuous (fun l : L => l * g⁻¹) from continuous_id.mul continuous_const)
  let k : s → K := fun l => ⟨(l.val : G) * (g : G)⁻¹, l.property⟩
  have hk : Continuous k :=
    ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const).subtype_mk _
  have hc : ContinuousOn f.val s := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (fun l : s => f.val l.val) = fun l : s => ρ (k l) (f.val g) := by
      funext l
      have hl : ι (k l) * g = l.val := by apply Subtype.ext; simp [k]
      rw [← hl, f.property]
    change Continuous (fun l : s => f.val l.val)
    rw [heq]
    exact (hρ (f.val g)).comp hk
  exact hs.continuousOn_iff.mp hc (by simp [s])

end Coinduction

section Admissibility

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {K L : Subgroup G}
  {π : G →* (V →L[ℂ] V)}

omit [IsTopologicalGroup G] in
/-- Admissibility for a subgroup implies admissibility for its overgroup by
restriction of the finite-dimensional donor. -/
theorem IsAdmissible.of_subgroup_le (hπ : IsAdmissible π K) (hle : K ≤ L) :
    IsAdmissible π L := by
  intro d τ hτ
  let ι := Subgroup.inclusion hle
  let τ₀ := τ.comp ι
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let : FiniteDimensional ℂ (intertwiners π K d τ₀) := hπ d τ₀ (hτ.comp hι)
  apply Submodule.finiteDimensional_of_le (S₂ := intertwiners π K d τ₀)
  exact fun _ h k x => h (ι k) x

/-- Admissibility for a group implies admissibility for an open subgroup
with two right cosets. The witness outside the subgroup specifies the
second coset. -/
theorem IsAdmissible.of_open_indexTwo (hπ : IsAdmissible π L) (hle : K ≤ L)
    (hopen : IsOpen {g : L | (g : G) ∈ K}) (a : L) (ha : (a : G) ∉ K)
    (hcoset : ∀ g : L, (g : G) ∉ K → (g : G) * (a : G)⁻¹ ∈ K) :
    IsAdmissible π K := by
  classical
  intro d τ hτ
  let W := Fin d → ℂ
  let ι := Subgroup.inclusion hle
  let ρ : Representation ℂ K W := Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom.comp τ
  let e := coinducedEvalEquiv hle ρ a ha hcoset
  let m := Module.finrank ℂ (W × W)
  let b₀ : (W × W) ≃ₗ[ℂ] (Fin m → ℂ) := (Module.finBasis ℂ (W × W)).equivFun
  let b := e.trans b₀
  let α := Representation.coind ι ρ
  let τ' : L →* Matrix (Fin m) (Fin m) ℂ :=
    LinearMap.toMatrixAlgEquiv'.toRingEquiv.toMonoidHom.comp
      (b.conjRingEquiv.toMonoidHom.comp α)
  have hρ (x : W) : Continuous (fun k : K => ρ k x) := hτ.matrix_mulVec continuous_const
  have hτ' : Continuous τ' := by
    apply continuous_matrix
    intro i j
    let z := b.symm (Pi.single j 1)
    have heq : (fun g : L => τ' g i j) = fun g => b₀ (z.val g, z.val (a * g)) i := by
      funext g
      change LinearMap.toMatrixAlgEquiv' (b.conjRingEquiv (α g)) i j = _
      rw [LinearMap.toMatrixAlgEquiv'_apply]
      change b₀ (e (α g z)) i = _
      rw [coinducedEvalEquiv_apply]
      change b₀ (z.val (1 * g), z.val (a * g)) i = _
      rw [one_mul]
    rw [heq]
    have hz : Continuous z.val := continuous_coinducedValue hle ρ hopen hρ z
    exact (continuous_apply i).comp (b₀.toLinearMap.continuous_of_finiteDimensional.comp
      (hz.prodMk (hz.comp (continuous_const.mul continuous_id))))
  let : FiniteDimensional ℂ (intertwiners π L m τ') := hπ m τ' hτ'
  have hτ'α (g : L) (x : Fin m → ℂ) : τ' g *ᵥ x = b (α g (b.symm x)) := by
    change LinearMap.toMatrixAlgEquiv' (b.conjRingEquiv (α g)) *ᵥ x = _
    rw [← Matrix.toLinAlgEquiv'_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    rfl
  let lift : (W →ₗ[ℂ] V) →ₗ[ℂ] ((Fin m → ℂ) →ₗ[ℂ] V) :=
    { toFun := fun T =>
        (T.comp (LinearMap.fst ℂ W W)) ∘ₗ b₀.symm.toLinearMap +
          ((π ((a : G)⁻¹)).toLinearMap ∘ₗ T.comp (LinearMap.snd ℂ W W)) ∘ₗ
            b₀.symm.toLinearMap
      map_add' := by intro S T; ext x; simp; abel
      map_smul' := by intro c T; ext x; simp }
  have hlift (T : W →ₗ[ℂ] V) (x : Fin m → ℂ) :
      lift T x = T ((b.symm x).val 1) + π ((a : G)⁻¹) (T ((b.symm x).val a)) := by
    have hcoords : b₀.symm x = ((b.symm x).val 1, (b.symm x).val a) := by
      apply b₀.injective
      rw [b₀.apply_symm_apply]
      exact (b.apply_symm_apply x).symm
    change T (b₀.symm x).1 + π ((a : G)⁻¹) (T (b₀.symm x).2) = _
    rw [hcoords]
  have hπmul (g h : G) (v : V) : π g (π h v) = π (g * h) v := by
    rw [map_mul]
    rfl
  have hswap (g : L) : ((a * g : L) : G) ∈ K ↔ (g : G) ∉ K := by
    constructor
    · intro hag hg
      exact ha (by simpa using K.mul_mem hag (K.inv_mem hg))
    · intro hg
      by_contra hag
      apply ha
      have hm := K.mul_mem (hcoset (a * g) hag) (K.inv_mem (hcoset g hg))
      change (a : G) * (g : G) * (a : G)⁻¹ * ((g : G) * (a : G)⁻¹)⁻¹ ∈ K at hm
      rwa [show (a : G) * (g : G) * (a : G)⁻¹ * ((g : G) * (a : G)⁻¹)⁻¹ = a by
        group] at hm
  have hlift_mem (T : intertwiners π K d τ) : lift T.val ∈ intertwiners π L m τ' := by
    intro g x
    rw [hlift, hlift, hτ'α, b.symm_apply_apply]
    let z := b.symm x
    change T.val (z.val (1 * g)) + π ((a : G)⁻¹) (T.val (z.val (a * g))) =
      π (g : G) (T.val (z.val 1) + π ((a : G)⁻¹) (T.val (z.val a)))
    rw [one_mul]
    have heval (k : K) (l : L) : T.val (z.val (ι k * l)) = π k.val (T.val (z.val l)) :=
      (congrArg T.val (z.property k l)).trans (T.property k (z.val l))
    have h₁ (l : L) (hl : (l : G) ∈ K) : T.val (z.val l) = π (l : G) (T.val (z.val 1)) := by
      have hli : ι ⟨l, hl⟩ * 1 = l := by
        rw [mul_one]
        exact Subtype.ext rfl
      simpa only [hli, Subgroup.coe_mk] using heval ⟨l, hl⟩ 1
    have ha' (l : L) (hl : (l : G) ∉ K) :
        T.val (z.val l) = π ((l : G) * (a : G)⁻¹) (T.val (z.val a)) := by
      have hla : ι ⟨(l : G) * (a : G)⁻¹, hcoset l hl⟩ * a = l := by
        apply Subtype.ext
        change (l : G) * (a : G)⁻¹ * (a : G) = l
        simp
      simpa only [hla, Subgroup.coe_mk] using heval ⟨(l : G) * (a : G)⁻¹, hcoset l hl⟩ a
    by_cases hg : (g : G) ∈ K
    · rw [h₁ g hg, ha' (a * g) (fun h => (hswap g).mp h hg)]
      rw [(π (g : G)).map_add, hπmul, hπmul]
      have heq : (a : G)⁻¹ * (((a * g : L) : G) * (a : G)⁻¹) = (g : G) * (a : G)⁻¹ := by
        change (a : G)⁻¹ * ((a : G) * (g : G) * (a : G)⁻¹) = _
        group
      rw [heq]
    · rw [ha' g hg, h₁ (a * g) ((hswap g).mpr hg)]
      rw [(π (g : G)).map_add, hπmul, hπmul]
      have heq : (a : G)⁻¹ * ((a * g : L) : G) = (g : G) := inv_mul_cancel_left _ _
      rw [heq, add_comm]
  let transfer := (lift.domRestrict (intertwiners π K d τ)).codRestrict
    (intertwiners π L m τ') hlift_mem
  apply Module.Finite.of_injective transfer
  intro S T h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  let z := e.symm (x, 0)
  have hz : (z.val 1, z.val a) = (x, 0) := e.apply_symm_apply (x, 0)
  have h₁ : z.val 1 = x := congrArg Prod.fst hz
  have h₀ : z.val a = 0 := congrArg Prod.snd hz
  have heq : lift S.val (b z) = lift T.val (b z) :=
    congrArg (fun R : intertwiners π L m τ' => R.val (b z)) h
  simpa only [hlift, b.symm_apply_apply, h₁, h₀, map_zero, add_zero] using heq

end Admissibility

end Langlands.Archimedean
