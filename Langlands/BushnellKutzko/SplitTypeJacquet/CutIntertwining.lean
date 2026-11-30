import Langlands.BushnellKutzko.SplitTypeJacquet.SupportFact
import Langlands.BushnellKutzko.IntertwiningTransport
import Langlands.BushnellKutzko.PositiveZeroSplitType

/-! # Intertwining the layer inflation with the cut contraction -/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko.BlockIdempotent
open scoped Pointwise

namespace Langlands.BushnellKutzko.SplitTypeJacquet

section Ring

variable {A : Type*} [Ring A] {e : A}

private theorem diagonal_conj_cutUnit (he : IsIdempotentElem e) (c : Aˣ)
    (hc : (c : A) * e = e * c) {x : A} (hx : (c : A) * x = x * c) :
    let t : Aˣ := cutUnit he c hc
    let y := (t : A) * x * ((t⁻¹ : Aˣ) : A)
    e * y * e = e * x * e ∧ (1 - e) * y * (1 - e) = (1 - e) * x * (1 - e) := by
  intro t y
  have het : e * (t : A) = e * c := by
    change e * (c * e + (1 - e)) = e * c
    rw [mul_add, ← mul_assoc e (c : A) e, ← hc, mul_assoc, he.eq, mul_one_sub_eq_zero he, add_zero]
  have hte : ((t⁻¹ : Aˣ) : A) * e = ((c⁻¹ : Aˣ) : A) * e := by
    change (((c⁻¹ : Aˣ) : A) * e + (1 - e)) * e = _
    rw [add_mul, mul_assoc, he.eq, one_sub_mul_eq_zero he, add_zero]
  have hft : (1 - e) * (t : A) = 1 - e := by
    change (1 - e) * (c * e + (1 - e)) = _
    rw [mul_add, hc, ← mul_assoc, one_sub_mul_eq_zero he, zero_mul, zero_add, he.one_sub.eq]
  have htf : ((t⁻¹ : Aˣ) : A) * (1 - e) = 1 - e := by
    change (((c⁻¹ : Aˣ) : A) * e + (1 - e)) * (1 - e) = _
    rw [add_mul, mul_assoc, mul_one_sub_eq_zero he, mul_zero, zero_add, he.one_sub.eq]
  constructor
  · calc
      e * y * e = (e * (t : A)) * x * (((t⁻¹ : Aˣ) : A) * e) := by simp [y, mul_assoc]
      _ = e * ((c : A) * x) * (((c⁻¹ : Aˣ) : A) * e) := by rw [het, hte, ← mul_assoc e c x]
      _ = e * x * e := by rw [hx]; simp [mul_assoc]
  · calc
      (1 - e) * y * (1 - e) =
          ((1 - e) * (t : A)) * x * (((t⁻¹ : Aˣ) : A) * (1 - e)) := by simp [y, mul_assoc]
      _ = (1 - e) * x * (1 - e) := by rw [hft, htf]

end Ring

section Restriction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (L : LatticeChain 𝒪[F] F V) (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
  {β : E} (hβ : Algebra.adjoin F ({β} : Set E) = ⊤)
  {J : Subgroup (Module.End F V)ˣ}
  (hU : relativeUnitFiltration L (subfieldEmbedding F E V β) 0 ≤ J)
  {W : Type*} [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ J W)
  {a : (L.subfieldChain E hE).CuspidalLayerData}

/-- Self-intertwining of the layer inflation is self-intertwining of the restriction of `ξ`
to `U(𝔅)`, whenever that restriction is equivalent to the inflation. -/
theorem intertwines_inflation_iff
    (e : Representation.Equiv (ξ.comp ((Subgroup.inclusion hU).comp
      (L.relativeUnitFiltrationEquiv hE hβ 0).toMonoidHom)) a.inflation)
    (x : (Module.End E V)ˣ) :
    Intertwines a.inflation a.inflation x ↔
      Intertwines (ξ.comp (Subgroup.inclusion hU)) (ξ.comp (Subgroup.inclusion hU))
        (relativeEndUnits E x) := by
  have hinj : Function.Injective (relativeEndUnits (F := F) (V := V) E) :=
    fun _ _ h => Units.ext (LinearMap.restrictScalars_injective F (congrArg Units.val h))
  have h := selfIntertwines_comp_mulEquiv_iff (relativeEndUnits E) hinj
    (L.relativeUnitFiltrationEquiv hE hβ 0) (fun _ => rfl) (ξ.comp (Subgroup.inclusion hU)) x
  exact ⟨fun hx => h.mp (selfIntertwines_of_equiv e.symm hx),
    fun hx => selfIntertwines_of_equiv e (h.mpr hx)⟩

end Restriction

section Coordinates

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)
  (𝓛 : LatticeChain 𝒪[F] F V) (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  (a : (𝓛.subfieldChain E hE).CuspidalLayerData) {m : ℕ} (hV : Module.finrank E V = m + 1)
  (j : ℕ)

local notation "L_E" => 𝓛.subfieldChain E hE
local notation "εE" => cutE φ hφ 𝓛 hE a hV j
local notation "εF" => cutF φ hφ 𝓛 hE a hV j

/-- The lift of `ζ_E` to `E`-linear automorphisms. -/
def zetaRelative : (Module.End E V)ˣ :=
  cutUnit (isIdempotentElem_cutIdem _ _ _ _ j)
    (scalarUnit (V := V) (unifUnitE : Eˣ).val (unifUnitE : Eˣ).ne_zero)
    (scalarUnit_comm _ _ εE)

theorem relativeEndUnits_zetaRelative :
    relativeEndUnits E (zetaRelative φ hφ 𝓛 hE a hV j) = zetaE φ hφ 𝓛 hE a hV j := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  rfl

set_option maxRecDepth 4096 in
/-- If an automorphism and its conjugate by `ζ_E` both preserve the chain, they have the
same reduction on the successive layers. -/
theorem layerReduction_zetaRelative (x : (L_E).unitFiltration 0)
    (hx : zetaRelative φ hφ 𝓛 hE a hV j * (x : (Module.End E V)ˣ) *
      (zetaRelative φ hφ 𝓛 hE a hV j)⁻¹ ∈ (L_E).unitFiltration 0) :
    (L_E).layerReduction a.basis ⟨_, hx⟩ = (L_E).layerReduction a.basis x := by
  let y : (L_E).unitFiltration 0 := ⟨_, hx⟩
  let X : Module.End E V := ((x : (Module.End E V)ˣ) : Module.End E V)
  let Y : Module.End E V := ((y : (Module.End E V)ˣ) : Module.End E V)
  have hdiag : εE * Y * εE = εE * X * εE ∧
      (1 - εE) * Y * (1 - εE) = (1 - εE) * X * (1 - εE) :=
    diagonal_conj_cutUnit (isIdempotentElem_cutIdem _ _ _ _ j)
      (scalarUnit (V := V) (unifUnitE : Eˣ).val (unifUnitE : Eˣ).ne_zero)
      (scalarUnit_comm _ _ εE) (scalarUnit_comm _ _ X)
  have hsum : Y - X = εE * (Y - X) * (1 - εE) + (1 - εE) * (Y - X) * εE := by
    calc
      Y - X = εE * Y * εE - εE * X * εE +
          ((1 - εE) * Y * (1 - εE) - (1 - εE) * X * (1 - εE)) +
          (εE * (Y - X) * (1 - εE) + (1 - εE) * (Y - X) * εE) := by noncomm_ring
      _ = _ := by rw [hdiag.1, hdiag.2, sub_self, sub_self, zero_add, zero_add]
  let D : Module.End F V := (Y - X).restrictScalars F
  have hyF : relativeEndUnits (F := F) E (y : (Module.End E V)ˣ) ∈ 𝓛.unitFiltration 0 := y.2
  have hxF : relativeEndUnits (F := F) E (x : (Module.End E V)ˣ) ∈ 𝓛.unitFiltration 0 := x.2
  have hD : D ∈ 𝓛.order := sub_mem (𝓛.mem_unitFiltration_zero.mp hyF).1
    (𝓛.mem_unitFiltration_zero.mp hxF).1
  have hsumF : D = εF * D * (1 - εF) + (1 - εF) * D * εF := by
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun hsum v
    have hD_apply (w : V) : D w = (Y - X) w := rfl
    simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
      LinearMap.sub_apply, cutF_apply, hD_apply] at h ⊢
    exact h
  have hrad : D ∈ 𝓛.endFiltration 1 := by
    rw [hsumF]
    exact add_mem (cutF_offDiagonal φ hφ 𝓛 hE a hV j hD).1
      (cutF_offDiagonal φ hφ 𝓛 hE a hV j hD).2
  funext i
  apply (Matrix.GeneralLinearGroup.toLin' (a.basis i)).injective
  apply Units.ext
  apply LinearMap.ext
  intro w
  obtain ⟨v, hv, rfl⟩ := (L_E).intervalMk_surjective (i : ℕ) ((i : ℕ) + 1 : ℤ) w
  change (Matrix.GeneralLinearGroup.toLin' (a.basis i) ((L_E).layerReduction a.basis y i)).toLinearEquiv
        ((L_E).intervalMk (i : ℕ) ((i : ℕ) + 1 : ℤ) v hv) =
      (Matrix.GeneralLinearGroup.toLin' (a.basis i) ((L_E).layerReduction a.basis x i)).toLinearEquiv
        ((L_E).intervalMk (i : ℕ) ((i : ℕ) + 1 : ℤ) v hv)
  rw [(L_E).layerReduction_spec, (L_E).layerReduction_spec, (L_E).intervalMk_eq_iff]
  exact (𝓛.mem_endFiltration.mp hrad) (i : ℕ) v hv

/-- The identity intertwines the layer inflation at the cut contraction. -/
theorem intertwines_inflation_zetaRelative
    [Nontrivial (PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ))] :
    Intertwines a.inflation a.inflation (zetaRelative φ hφ 𝓛 hE a hV j) := by
  refine (selfIntertwines_iff a.inflation _).mpr ⟨LinearMap.id, ?_, ?_⟩
  · intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ))
    exact hv (LinearMap.congr_fun hz v)
  · intro x hx v
    have hr := layerReduction_zetaRelative φ hφ 𝓛 hE a hV j x hx
    simp [LatticeChain.CuspidalLayerData.inflation, hr]

/-- The double coset description of intertwining supplies an intertwiner at the cut
contraction and the support condition on the contracted upper subgroup. -/
theorem intertwines_cut_and_support
    [Nontrivial (PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ))]
    (hj : j < (centralizerChain φ hφ 𝓛 hE).period)
    (hsep : ∀ i i' : Fin (L_E).period, (i : ℕ) < j → j ≤ (i' : ℕ) →
      a.factorClass i ≠ a.factorClass i')
    {J : Subgroup (Module.End F V)ˣ}
    (hJO : J ≤ 𝓛.unitFiltration 0)
    (hUB : ∀ g : (Module.End E V)ˣ, g ∈ (L_E).unitFiltration 0 → relativeEndUnits E g ∈ J)
    (hcontr : IsTypeContraction J (upperGroup εF) (leviGroup εF) (lowerGroup εF)
      (zetaE φ hφ 𝓛 hE a hV j))
    {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ J W)
    (hI : representationSelfIntertwining ρ =
      ((J : Set (Module.End F V)ˣ) * (relativeEndUnits E '' representationSelfIntertwining a.inflation)) *
        (J : Set (Module.End F V)ˣ)) :
    Intertwines ρ ρ (zetaE φ hφ 𝓛 hE a hV j) ∧
      ∀ y ∈ upperGroup εF,
        zetaE φ hφ 𝓛 hE a hV j * y * (zetaE φ hφ 𝓛 hE a hV j)⁻¹ ∈ J →
        Intertwines ρ ρ y → y ∈ J := by
  constructor
  · change zetaE φ hφ 𝓛 hE a hV j ∈ representationSelfIntertwining ρ
    rw [hI, ← relativeEndUnits_zetaRelative]
    exact ⟨_, ⟨1, J.one_mem, _, ⟨_, intertwines_inflation_zetaRelative φ hφ 𝓛 hE a hV j, rfl⟩,
      one_mul _⟩, 1, J.one_mem, mul_one _⟩
  · intro y hyU hyJ hyI
    refine mem_of_mem_selfIntertwining φ hφ 𝓛 hE a hV hj hsep J (fun _ hg => hJO hg)
      hUB hcontr.factor ρ ?_ hyU hyJ hyI
    intro x hx
    rw [hI] at hx
    obtain ⟨_, ⟨j₁, hj₁, _, ⟨b, hb, rfl⟩, rfl⟩, j₂, hj₂, rfl⟩ := hx
    exact ⟨j₁, hj₁, b, hb, j₂, hj₂, rfl⟩

end Coordinates

end Langlands.BushnellKutzko.SplitTypeJacquet
