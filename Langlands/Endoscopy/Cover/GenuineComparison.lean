import Langlands.Endoscopy.Cover.GaugeLimit

/-! # Comparing double covers by the squares of genuine characters -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open scoped _root_.Topology

namespace GenuineCharacter

variable {S X Y : Type*} [Group S] [Group X] [Group Y]
  [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  {i : rootsOfUnity 2 ℂ →* X} {p : X →* S} (hX : TopologicalGroup.IsSES i p)
  (χ : GenuineCharacter i) {j : rootsOfUnity 2 ℂ →* Y} {q : Y →* S}
  (hY : TopologicalGroup.IsSES j q) (ψ : GenuineCharacter j)

include hX χ in
theorem fibre (x y : X) (h : p x = p y) : ∃ ε : rootsOfUnity 2 ℂ,
    x = i ε * y ∧ χ.val x / χ.val y = (ε : ℂˣ) := by
  obtain ⟨ε, hε⟩ := (hX.mulExact (x / y)).mp (by rw [map_div, h, div_self'])
  refine ⟨ε, div_eq_iff_eq_mul.mp hε.symm, ?_⟩
  rw [← map_div, ← hε, χ.property]
  rfl

include hX χ in
theorem joint_injective {x y : X} (h : p x = p y) (he : χ.val x = χ.val y) : x = y := by
  obtain ⟨ε, hx, hε⟩ := fibre hX χ x y h
  have : ε = 1 := Subtype.ext (hε.symm.trans (div_eq_one.mpr he))
  rw [hx, this, map_one, one_mul]

include hX χ in
theorem sq_eq_of_same_base {x y : X} (h : p x = p y) : χ.val x ^ 2 = χ.val y ^ 2 := by
  obtain ⟨ε, _, hε⟩ := fibre hX χ x y h
  rw [← div_eq_one, ← div_pow, hε]
  exact (mem_rootsOfUnity _ _).mp ε.property

include hX χ in
theorem exists_in_fibre (s : S) (a : ℂˣ) (h : ∀ x, p x = s → χ.val x ^ 2 = a ^ 2) :
    ∃ x, p x = s ∧ χ.val x = a := by
  obtain ⟨x, hx⟩ := hX.isOpenQuotientMap.surjective s
  let ε : rootsOfUnity 2 ℂ := ⟨a / χ.val x, (mem_rootsOfUnity _ _).mpr (by
    rw [div_pow, h x hx, div_self'])⟩
  refine ⟨i ε * x, ?_, ?_⟩
  · rw [map_mul, (hX.mulExact (i ε)).mpr ⟨ε, rfl⟩, one_mul, hx]
  · rw [map_mul, χ.property]
    exact div_mul_cancel _ _

include hX χ in
/-- A cover-valued map is continuous as soon as the base point and one genuine
character value vary continuously. -/
theorem continuous_of_coordinates {Z : Type*} [TopologicalSpace Z] (f : Z → X)
    (hp : Continuous (p ∘ f)) (hc : Continuous (χ.val ∘ f)) : Continuous f := by
  let B : Set ℂˣ := Set.range (fun ε : rootsOfUnity 2 ℂ => (ε : ℂˣ)) \ {1}
  have hB : IsClosed B := (Set.finite_range (fun ε : rootsOfUnity 2 ℂ => (ε : ℂˣ))).sdiff.isClosed
  apply continuous_iff_continuousAt.mpr
  intro z
  have hu : {t : ℂˣ × ℂˣ | t.1 / t.2 ∈ Bᶜ} ∈ 𝓝 (χ.val (f z), χ.val (f z)) := by
    apply (continuous_fst.div' continuous_snd).continuousAt.preimage_mem_nhds
    apply hB.isOpen_compl.mem_nhds
    change χ.val (f z) / χ.val (f z) ∉ B
    rw [div_self']
    exact fun hb => hb.2 rfl
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hu
  intro N hN
  change f ⁻¹' N ∈ 𝓝 z
  have him := hX.isOpenQuotientMap.isOpenMap.image_mem_nhds
    (Filter.inter_mem hN (χ.val.continuous.continuousAt.preimage_mem_nhds hV))
  filter_upwards [hp.continuousAt.preimage_mem_nhds him,
    hc.continuousAt.preimage_mem_nhds hU] with w hw hw'
  obtain ⟨x, ⟨hx, hVx⟩, hxw⟩ := hw
  obtain ⟨ε, _, hε⟩ := fibre hX χ (f w) x hxw.symm
  have hn : χ.val (f w) / χ.val x ∉ B := hUV (a := (χ.val (f w), χ.val x)) ⟨hw', hVx⟩
  have he : χ.val (f w) = χ.val x := by
    by_contra hne
    exact hn ⟨⟨ε, hε.symm⟩, fun h => hne (div_eq_one.mp h)⟩
  change f w ∈ N
  rw [joint_injective hX χ hxw.symm he]
  exact hx

include hX χ hY ψ in
theorem comparison (hsq : ∀ x y, p x = q y → χ.val x ^ 2 = ψ.val y ^ 2) :
    ∃ e : X ≃ₜ* Y, (∀ ε, e (i ε) = j ε) ∧ (∀ x, q (e x) = p x) ∧
      ∀ x, ψ.val (e x) = χ.val x := by
  choose f hf hf' using fun x => exists_in_fibre hY ψ (p x) (χ.val x)
    (fun y hy => (hsq x y hy.symm).symm)
  choose g hg hg' using fun y => exists_in_fibre hX χ (q y) (ψ.val y)
    (fun x hx => hsq x y hx)
  let e : X ≃ₜ* Y := {
    toFun := f
    invFun := g
    left_inv := fun x => joint_injective hX χ ((hg _).trans (hf x)) ((hg' _).trans (hf' x))
    right_inv := fun y => joint_injective hY ψ ((hf _).trans (hg y)) ((hf' _).trans (hg' y))
    map_mul' := fun x y => joint_injective hY ψ (by rw [hf, map_mul, map_mul, hf, hf])
      (by rw [hf', map_mul, map_mul, hf', hf'])
    continuous_toFun := continuous_of_coordinates hY ψ f
      (by rw [show q ∘ f = p from funext hf]; exact hX.isOpenQuotientMap.continuous)
      (by rw [show ψ.val ∘ f = χ.val from funext hf']; exact χ.val.continuous)
    continuous_invFun := continuous_of_coordinates hX χ g
      (by rw [show p ∘ g = q from funext hg]; exact hY.isOpenQuotientMap.continuous)
      (by rw [show χ.val ∘ g = ψ.val from funext hg']; exact ψ.val.continuous) }
  refine ⟨e, ?_, hf, hf'⟩
  intro ε
  change f (i ε) = j ε
  apply joint_injective hY ψ
  · rw [hf, (hX.mulExact _).mpr ⟨ε, rfl⟩, (hY.mulExact _).mpr ⟨ε, rfl⟩]
  · rw [hf', χ.property, ψ.property]

end GenuineCharacter

section Limit

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {Y : Type*} [Group Y] [TopologicalSpace Y] (e : ∀ i, G i ≃ₜ* Y)

/-- The change of presentation through a common topological group. -/
def comparisonTransition (i j : I) : G i ≃ₜ* G j := (e i).trans (e j).symm

theorem comparisonTransition_apply (i j : I) (x : G i) :
    e j (comparisonTransition e i j x) = e i x :=
  (e j).apply_symm_apply _

theorem comparisonTransition_self (i : I) (x : G i) :
    comparisonTransition e i i x = x := (e i).symm_apply_apply _

theorem comparisonTransition_comp (i j k : I) (x : G i) :
    comparisonTransition e j k (comparisonTransition e i j x) = comparisonTransition e i k x := by
  apply (e k).injective
  rw [comparisonTransition_apply, comparisonTransition_apply, comparisonTransition_apply]

/-- A compatible tuple is determined by the image of any one of its components. -/
def comparisonLimit (i : I) : ↥(gaugeLimit (comparisonTransition e)) ≃ₜ* Y where
  toFun x := e i (x.val i)
  invFun y := ⟨fun j => (e j).symm y, fun j k => by
    apply (e k).injective
    rw [comparisonTransition_apply, ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]⟩
  left_inv x := Subtype.ext (funext fun j => x.property i j)
  right_inv y := (e i).apply_symm_apply y
  map_mul' x y := map_mul (e i) (x.val i) (y.val i)
  continuous_toFun := (e i).continuous.comp ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := (continuous_pi fun j => (e j).symm.continuous).subtype_mk _

theorem comparisonLimit_apply (i j : I) (x : gaugeLimit (comparisonTransition e)) :
    comparisonLimit e i x = e j (x.val j) := by
  change e i (x.val i) = _
  exact (comparisonTransition_apply e i j _).symm.trans (congrArg (e j) (x.property i j))

end Limit

end Langlands.Endoscopy.Cover
