import Langlands.Endoscopy.Generic.TensorSlices
import Langlands.Endoscopy.Generic.OrbitTensorProof

/-! # Taking rectangles of isolating orbital slices -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory HarmonicAnalysis.UnitConjugation Filter
open Hecke.TestFunction HarmonicAnalysis.Distribution.TensorProductProof

universe g h i j o p k l

private theorem rectangle {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Set Y} {V : Set Z} (hu : IsClopen U) (ku : IsCompact U)
    (hv : IsClopen V) (kv : IsCompact V) :
    characteristic (hu.prod hv) (ku.prod kv) =
      SchwartzBruhat.tensor (characteristic hu ku) (characteristic hv kv) := by
  ext ⟨y,z⟩
  change characteristic _ _ (y,z) = characteristic _ _ y * characteristic _ _ z
  by_cases hy : y ∈ U <;> by_cases hz : z ∈ V <;>
    simp [characteristic_apply, Set.indicator, hy, hz]

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    [SecondCountableTopology G] [SecondCountableTopology H]
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    [MulAction G Y] [MulAction H Z] [MulAction (G × H) (Y × Z)]

private theorem slice_prod {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y] [IsModuleTopology F Y]
    [AddCommGroup Z] [Module F Z] [IsModuleTopology F Z]
    {A : OrbitTerm μ Y} {B : OrbitTerm ν Z} {T : OrbitTerm (μ.prod ν) (Y × Z)}
    (h : TensorTerm A B T) (s : Fˣ) (n : ℕ) (U : Set Y) (V : Set Z) :
    T.slice s n (U ×ˢ V) = A.slice s n U * B.slice s n V := by
  let U' := {y : Y | (s ^ 2) ^ n • y ∈ U}
  let V' := {z : Z | (s ^ 2) ^ n • z ∈ V}
  change ((orbitVolume T (U' ×ˢ V')).toReal : ℂ) =
    ((orbitVolume A U').toReal : ℂ) * ((orbitVolume B V').toReal : ℂ)
  rw [h.2.2.2, ENNReal.toReal_mul, Complex.ofReal_mul]

private theorem value_prod [LocallyCompactSpace Y] [LocallyCompactSpace Z]
    [TotallyDisconnectedSpace Y] [TotallyDisconnectedSpace Z]
    {A : OrbitRow μ Y} {B : OrbitRow ν Z} {T : OrbitRow (μ.prod ν) (Y × Z)}
    (h : TensorRow A B T) : T.value = Distribution.tensor A.value B.value := by
  obtain ⟨e, he⟩ := h
  apply LinearMap.ext
  intro φ
  obtain ⟨n, f, g, rfl⟩ := exists_eq_sum_tensor φ
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Distribution.tensor_apply_tensor]
  unfold OrbitRow.value
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [(he a b).2.1, (he a b).2.2.1, Distribution.tensor_apply_tensor]
  ring
end

set_option maxHeartbeats 700000 in
theorem tensorSlices : TensorSlicesStatement.{g,h,i,j,o,p,k,l} := by
  intro G _ _ _ _ _ _ _ _ μ _ _ H _ _ _ _ _ _ _ _ ν _ _ Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ act A B
  constructor
  · choose t ht using fun a b => orbitTensor μ ν act (A.term a) (B.term b)
    let e : Fin A.count × Fin B.count ≃ Fin (A.count * B.count) := finProdFinEquiv
    refine ⟨⟨_, fun j => t (e.symm j).1 (e.symm j).2⟩, e, fun a b => ?_⟩
    change TensorTerm _ _ (t (e.symm (e (a,b))).1 (e.symm (e (a,b))).2)
    rw [e.symm_apply_apply]
    exact ht a b
  intro T hT
  refine ⟨value_prod hT, ?_⟩
  obtain ⟨e, he⟩ := hT
  intro F _ _ _ _ _ _ _ _ _ _ I J O P _ _ D E s Δ Δ' hA hB
  rintro ⟨r,t⟩
  obtain ⟨U, hu, ku, a, x, m, hm, hr, hro, hwa, hsa⟩ := hA r
  obtain ⟨V, hv, kv, b, y, p, hp, ht, hto, hwb, hsb⟩ := hB t
  refine ⟨U ×ˢ V, hu.prod hv, ku.prod kv, e (a,b), x*y, m*p, mul_ne_zero hm hp,
    ?_, ?_, ?_, ?_⟩
  · change Distribution.tensor (D.regular r) (E.regular t) _ = _
    rw [rectangle hu ku hv kv, Distribution.tensor_apply_tensor, hr, ht]
  · rintro ⟨r',t'⟩ hne
    change Distribution.tensor (D.regular r') (E.regular t') _ = _
    rw [rectangle hu ku hv kv, Distribution.tensor_apply_tensor]
    by_cases h : r' = r
    · rw [hto t' (fun h' => hne (Prod.ext h h')), mul_zero]
    · rw [hro r' h, zero_mul]
  · rw [(he a b).2.1, hwa, hwb]
    change _ = Δ r * Δ' t * _
    ring
  · filter_upwards [hsa, hsb] with n hn hn'
    constructor
    · change x * y * (dilationRadius s ^ (D.dim + E.dim)) ^ n * _ = _
      rw [slice_prod (he a b), pow_add, mul_pow, ← hn.1, ← hn'.1]
      ring
    · intro j hne g hmem
      obtain ⟨⟨a',b'⟩,rfl⟩ := e.surjective j
      rw [(he a' b').1, act] at hmem
      apply hne
      have ea : a' = a := Classical.byContradiction fun h => hn.2 a' h g.1 hmem.1
      have eb : b' = b := Classical.byContradiction fun h => hn'.2 b' h g.2 hmem.2
      rw [ea, eb]

end Langlands.Endoscopy.Generic
