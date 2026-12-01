import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetFinite
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Finite expansions of normalized archimedean slices

The compact orbit span of a section provides one finite family of inducing vectors
for all of its compact slices. Its coordinate functions extend to smooth, right
compact-finite functions on the archimedean group. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

universe u

open scoped Classical Matrix.Norms.Operator

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open NumberField AdelicBlockParabolic Automorphic AdelicBlockDeterminantCharacter
open RankinSelbergGlobal (IsStandardAdditiveCharacter)
open RankinSelbergGlobal.ArchimedeanWhittakerEvaluation (coefficient)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

private theorem exists_finiteCompactDatum_coord
    (V : Subrepresentation (compactRightAction F (r + t + 2)))
    [FiniteDimensional ℂ V.toSubmodule] {f : ArchimedeanGL.SmoothFunctions F (r + t + 2)}
    (hf : f ∈ V.toSubmodule) (L : Module.Dual ℂ V.toSubmodule) :
    ∃ a : InfiniteAdelicGL F (r + t + 2) → ℂ, IsFiniteCompactDatum a ∧
      ∀ k : standardInfiniteCompact F (r + t + 2),
        a k.val = L ⟨compactRightAction F (r + t + 2) k f, V.apply_mem_toSubmodule k hf⟩ := by
  let U := ArchimedeanGL.smoothFunctions F (r + t + 2)
  obtain ⟨s, c, hc⟩ := exists_dual_eq_sum_eval V.toSubmodule U.subtype
    (fun v _ h => Subtype.ext h) L
  let A : ArchimedeanGL.SmoothFunctions F (r + t + 2) →ₗ[ℂ] (InfiniteAdelicGL F (r + t + 2) → ℂ) :=
    ∑ p ∈ s, c p • (LinearMap.funLeft ℂ ℂ (fun g => p * g)).comp U.subtype
  have hA (v : ArchimedeanGL.SmoothFunctions F (r + t + 2)) (g : InfiniteAdelicGL F (r + t + 2)) :
      A v g = ∑ p ∈ s, c p * v.val (p * g) := by
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.funLeft_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  let W := V.toSubmodule.map A
  refine ⟨A f, ⟨W, inferInstance, Submodule.mem_map_of_mem hf, ?_, ?_⟩, fun k => ?_⟩
  · intro b hb
    obtain ⟨v, -, rfl⟩ := Submodule.mem_map.mp hb
    have e : A v = ∑ p ∈ s, c p • (fun g => v.val (p * g)) := by
      ext g
      rw [hA]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (smoothFunctions_mul_left v p)
  · intro b hb k
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hb
    refine Submodule.mem_map.mpr ⟨_, V.apply_mem_toSubmodule k hv, ?_⟩
    ext g
    rw [hA, hA]
    refine Finset.sum_congr rfl fun p _ => congrArg (c p * ·) ?_
    exact congrArg v.val (mul_assoc p g k.val)
  · rw [hA, hc]
    rfl

private theorem IsFiniteCompactDatum.const_mul
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : IsFiniteCompactDatum a) (c : ℂ) :
    IsFiniteCompactDatum (fun g => c * a g) := by
  obtain ⟨V, hfin, hmem, hsm, hstable⟩ := ha
  exact ⟨V, hfin, V.smul_mem c hmem, hsm, hstable⟩

private def sliceAtOne :
    ArchimedeanGL.SmoothFunctions F (r + t + 2) →ₗ[ℂ] (InfiniteLevi F (blockShape r t) → ℂ) :=
  LinearMap.pi fun m =>
    (leviHalfCharacter F (blockShape r t)
      (AdelicBlockParabolic.leviPair F (blockShape r t) m 1) : ℂ)⁻¹ •
      (LinearMap.proj ((blockShape r t).leviEmbedding (InfiniteAdeleRing F) m)).comp
        (ArchimedeanGL.smoothFunctions F (r + t + 2)).subtype

private theorem sliceAtOne_compactRightAction (f : ArchimedeanGL.SmoothFunctions F (r + t + 2))
    (k : standardInfiniteCompact F (r + t + 2)) :
    sliceAtOne (compactRightAction F (r + t + 2) k f) = infiniteNormalizedSlice f.val k.val := by
  funext m
  rfl

private theorem exists_compact_sliceExpansion {γ : Type u}
    (w : γ → InfiniteLevi F (blockShape r t) → ℂ)
    {f : ArchimedeanGL.SmoothFunctions F (r + t + 2)}
    (hf : IsInducedSection (Submodule.span ℂ (Set.range w)) f) :
    ∃ (ι : Type u) (_ : Fintype ι) (a : ι → InfiniteAdelicGL F (r + t + 2) → ℂ)
      (x : ι → γ), (∀ i, IsFiniteCompactDatum (a i)) ∧
      ∀ (k : standardInfiniteCompact F (r + t + 2)) (m : InfiniteLevi F (blockShape r t)),
        infiniteNormalizedSlice f.val k.val m = ∑ i, a i k.val * w (x i) m := by
  let ρ := compactRightAction F (r + t + 2)
  let V := FiniteVectors.orbitSubrepresentation ρ f
  have : FiniteDimensional ℂ V.toSubmodule := hf.2.2
  letI : AddCommGroup ↥V.toSubmodule := Submodule.addCommGroup _
  have : Module.Free ℂ ↥V.toSubmodule := Module.Free.of_divisionRing ℂ _
  let b := Module.finBasis ℂ V.toSubmodule
  let W := Submodule.span ℂ (Set.range w)
  have hV : V.toSubmodule ≤ W.comap sliceAtOne := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change sliceAtOne (compactRightAction F (r + t + 2) k f) ∈ W
    rw [sliceAtOne_compactRightAction]
    exact hf.2.1 k
  have hmem (i : Fin (Module.finrank ℂ V.toSubmodule)) : sliceAtOne (b i).val ∈ W :=
    hV (b i).property
  choose d hd using fun i => (Finsupp.mem_span_range_iff_exists_finsupp (R := ℂ)).mp (hmem i)
  choose A hA hcoord using fun i => exists_finiteCompactDatum_coord V
    (FiniteVectors.self_mem_orbitSpan ρ f) (b.coord i)
  let ι := Σ i, {x // x ∈ (d i).support}
  refine ⟨ι, inferInstance, fun q g => d q.1 q.2.val * A q.1 g, fun q => q.2.val,
    fun q => (hA q.1).const_mul _, fun k m => ?_⟩
  let v : V.toSubmodule := ⟨ρ k f, FiniteVectors.action_mem_orbitSpan ρ k f⟩
  let L := (LinearMap.proj m).comp ((sliceAtOne (F := F) (r := r) (t := t)).comp V.toSubmodule.subtype)
  have hb := congrArg L (b.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul] at hb
  change ∑ i, b.repr v i * sliceAtOne (b i).val m = sliceAtOne (compactRightAction F _ k f) m at hb
  rw [sliceAtOne_compactRightAction] at hb
  rw [← hb, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrFun (hd i) m
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
  change b.repr v i * sliceAtOne (b i).val m =
    ∑ z : ↥(d i).support, (d i z.val * A i k.val) * w z.val m
  rw [← hi, Finset.mul_sum,
    Finset.sum_coe_sort (d i).support (fun z => (d i z * A i k.val) * w z m)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : A i k.val = b.repr v i := hcoord i k
  rw [he, ← mul_assoc, mul_comm (d i z) (b.repr v i)]

variable [CompactSpace (AdeleQuotient F)]

private local instance (m : ℕ) : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (R : OperatorRealization F n) : AddCommGroup R.Space :=
  Submodule.addCommGroup _

variable (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t)
  (ψ : AddChar (Adeles F) ℂ) (hψ : IsStandardAdditiveCharacter F ψ)

/-- The product of two cuspidal Whittaker functions at finite component `1`. -/
def infinitePairWhittaker (x : T.Space) (y : (dualRealization T').Space)
    (m : InfiniteLevi F (blockShape r t)) : ℂ :=
  (coefficient T ψ hψ 1 x).val (m (0 : Fin 2)) *
    (coefficient (dualRealization T') ψ hψ 1 y).val (m (1 : Fin 2))

private theorem leviWhittakerSpace_eq_span (S : Finset (FinitePlace F)) :
    leviWhittakerSpace (whittakerSpace T ψ hψ S) (whittakerSpace (dualRealization T') ψ hψ S) =
    Submodule.span ℂ (Set.range fun v : sphericalSubmodule T S ×
      sphericalSubmodule (dualRealization T') S => infinitePairWhittaker T T' ψ hψ v.1.val v.2.val) := by
  unfold leviWhittakerSpace
  congr 1
  ext w
  constructor
  · rintro ⟨⟨f, g⟩, rfl⟩
    obtain ⟨x, hx, hx'⟩ := Submodule.mem_map.mp f.property
    obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.mp g.property
    refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
    funext m
    change (coefficient T ψ hψ 1 x).val (m (0 : Fin 2)) *
      (coefficient (dualRealization T') ψ hψ 1 y).val (m (1 : Fin 2)) = _
    rw [hx', hy']
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(⟨_, Submodule.mem_map_of_mem x.property⟩, ⟨_, Submodule.mem_map_of_mem y.property⟩), rfl⟩

variable {T T' ψ hψ}

/-- A smooth compact-finite induced section has a single finite expansion of its normalized
compact slices, with smooth compact-finite coefficient functions and cuspidal vectors
spherical outside the given set of finite places. -/
theorem IsInducedSection.exists_sliceExpansion {S : Finset (FinitePlace F)}
    {f : ArchimedeanGL.SmoothFunctions F (r + t + 2)}
    (hf : IsInducedSection
      (leviWhittakerSpace (whittakerSpace T ψ hψ S) (whittakerSpace (dualRealization T') ψ hψ S)) f) :
    ∃ (ι : Type u) (_ : Fintype ι) (a : ι → InfiniteAdelicGL F (r + t + 2) → ℂ)
      (x : ι → T.Space) (y : ι → (dualRealization T').Space),
      (∀ i, IsFiniteCompactDatum (a i)) ∧
      (∀ i, RankinSelbergGlobal.IsSphericalOutside F T S (x i)) ∧
      (∀ i, RankinSelbergGlobal.IsSphericalOutside F (dualRealization T') S (y i)) ∧
      ∀ (k : standardInfiniteCompact F (r + t + 2)) (m : InfiniteLevi F (blockShape r t)),
        infiniteNormalizedSlice f.val k.val m =
          ∑ i, a i k.val * infinitePairWhittaker T T' ψ hψ (x i) (y i) m := by
  let w := fun p : sphericalSubmodule T S × sphericalSubmodule (dualRealization T') S =>
    infinitePairWhittaker T T' ψ hψ p.1.val p.2.val
  have hw : IsInducedSection (Submodule.span ℂ (Set.range w)) f :=
    leviWhittakerSpace_eq_span T T' ψ hψ S ▸ hf
  obtain ⟨ι, hι, a, x, ha, hslice⟩ := exists_compact_sliceExpansion w hw
  exact ⟨ι, hι, a, fun i => (x i).1.val, fun i => (x i).2.val, ha,
    fun i => (x i).1.property, fun i => (x i).2.property, hslice⟩

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
