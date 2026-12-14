import Langlands.Shimura.PEL.HarrisKottwitzCMResidueEmbedding
import Langlands.Shimura.PEL.HarrisKottwitzCompletedOrder
import Langlands.Shimura.Unitary.KottwitzGeometricDescent
import Mathlib.Data.Matrix.Basis

/-! # Reduction of the completed order in geometric coordinates -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] {j : L →+* K} {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
  {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
  {k : Type} [Field k] (r : ResidueField (geometricIntegers p) →+* k)

local notation "v₀" => rationalPrimePlace p
local notation "Ow" w => adicCompletionIntegers K (Subtype.val w)
local notation "W" => FinitePlacesAbove K v₀
set_option quotPrecheck false
local notation "M" => (∀ w : W, Matrix (Fin n) (Fin n) (Ow w))
local notation "V" => ((K →+* ℂ) → Matrix (Fin n) (Fin n) k)
local notation "ι" => integralMatrixInclusion p K n

/-- The embedding on integers of the completion indexed by a geometric label. -/
def placeInteger (i : K →+* ℂ) : (Ow (harrisPlace p θ i)) →+* geometricIntegers p :=
  ((B.placeEmbedding i).comp (Ow (harrisPlace p θ i)).toSubring.subtype).codRestrict
    (geometricIntegers p) fun x => (B.integers i x.val).mpr x.property

/-- Simultaneous geometric reduction of the integral matrix factors. -/
def matrixReduction : M →+* V :=
  RingHom.pi fun i => ((r.comp ((residue _).comp (placeInteger B i))).mapMatrix).comp
    (Pi.evalRingHom _ (harrisPlace p θ i))

omit [IsScalarTower E K A] in
theorem matrixReduction_apply (x : M) (i : K →+* ℂ) (a b : Fin n) :
    matrixReduction B r x i a b =
      r (residue _ (placeInteger B i (x (harrisPlace p θ i) a b))) := rfl

theorem matrixReduction_smul (z : ℤ_[p]) (x : M) :
    ∃ a : k, matrixReduction B r (z • x) = a • matrixReduction B r x := by
  let i₀ : K →+* ℂ := Classical.arbitrary _
  let t (i : K →+* ℂ) := placeInteger B i (algebraMap ℤ_[p] (Ow (harrisPlace p θ i)) z)
  have ht (i : K →+* ℂ) : (t i).val = baseEmbedding p
      (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ z).val :=
    B.placeEmbedding_completionMap (Nat.zero_lt_one.trans D.rank_gt_one) i _
  refine ⟨r (residue _ (t i₀)), ?_⟩
  ext i a b
  have he : t i = t i₀ := Subtype.ext ((ht i).trans (ht i₀).symm)
  simp only [matrixReduction_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, ← he]

omit [IsScalarTower E K A] in
theorem matrixReduction_span (hu : IsUnramifiedAt v₀ K) :
    Submodule.span k (Set.range (matrixReduction B r)) = ⊤ := by
  classical
  let N := Submodule.span k (Set.range (matrixReduction B r))
  let entry (a b : Fin n) : (K →+* ℂ) → k → Matrix (Fin n) (Fin n) k :=
    fun _ x => Matrix.single a b x
  have h (a b : Fin n) (f : (K →+* ℂ) → k) : (fun i => entry a b i (f i)) ∈ N := by
    have hf : f ∈ Submodule.span k (Set.range fun x : 𝓞 K => fun i : K →+* ℂ =>
        r (cmResidueEmbedding θ i x)) := by rw [span_cmResidueEmbedding θ hu r]; trivial
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      let y (w : W) : Ow w := ⟨algebraMap K _ z.val,
        valuation_embedding_le_one (Valued.v : Valuation (adicCompletion K w.1) (WithZero (Multiplicative ℤ))) (algebraMap K _) z⟩
      apply Submodule.subset_span
      refine ⟨fun w => Matrix.single a b (y w), ?_⟩
      ext i u v
      have hy : placeInteger B i (y (harrisPlace p θ i)) = cmIntegralEmbedding θ i z :=
        Subtype.ext (B.restricts i z.val)
      simp only [matrixReduction_apply, entry, Matrix.single_apply]
      split
      · exact congrArg (fun t => r (residue _ t)) hy
      · exact (congrArg (fun t => r (residue _ t)) (map_zero (placeInteger B i))).trans
          (by simp)
    | zero => simp [entry]; exact N.zero_mem
    | add f g _ _ hf hg => simpa [entry, Matrix.single_add, Pi.add_def] using N.add_mem hf hg
    | smul a f _ hf => simpa [entry, Pi.smul_def, Matrix.smul_single] using N.smul_mem a hf
  apply top_unique
  intro x _
  have he : x = ∑ a, ∑ b, fun i => entry a b i (x i a b) := by
    funext i
    simp only [Finset.sum_apply, entry]
    exact Matrix.matrix_eq_sum_single (x i)
  rw [he]
  exact N.sum_mem fun a _ => N.sum_mem fun b _ => h a b _

variable (H : Dat.CompletedOrderChart)

omit [IsTotallyComplex K] in
private theorem matrixInclusion_injective : Function.Injective (integralMatrixInclusion p K n) := by
  intro x y he
  funext w
  apply Matrix.ext
  intro a b
  apply Subtype.ext
  exact congrArg (fun t : MatrixProduct K v₀ n => t w a b) he

private theorem orderCoordinates_exists (x : Dat.order) : ∃ y : M, ι y =
    padicMatrixChart H.charts ((1 : ℚ_[p]) ⊗ₜ[ℚ] (x : A)) := by
  change padicMatrixChart H.charts ((1 : ℚ_[p]) ⊗ₜ[ℚ] (x : A)) ∈ integralMatrixOrder p K n
  rw [H.mem_iff]
  exact Submodule.subset_span ⟨x, x.property, rfl⟩

/-- The order written in integral matrix coordinates at all places over `p`. -/
def orderCoordinates (H : Dat.CompletedOrderChart) : Dat.order →+* M := by
  let e := (padicMatrixChart H.charts).toRingHom.comp
    ((Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℚ_[p] ⊗[ℚ] A).toRingHom.comp Dat.order.val.toRingHom)
  have he (x : Dat.order) : ∃ y : M, ι y = e x := orderCoordinates_exists H x
  exact
    { toFun := fun x => (he x).choose
      map_one' := matrixInclusion_injective (by rw [(he _).choose_spec, map_one, map_one])
      map_zero' := matrixInclusion_injective (by rw [(he _).choose_spec, map_zero, map_zero])
      map_mul' := fun x y => matrixInclusion_injective (by
        rw [(he _).choose_spec, map_mul, map_mul, (he _).choose_spec, (he _).choose_spec])
      map_add' := fun x y => matrixInclusion_injective (by
        rw [(he _).choose_spec, map_add, map_add, (he _).choose_spec, (he _).choose_spec]) }

theorem orderCoordinates_spec (x : Dat.order) : ι (orderCoordinates H x) =
    padicMatrixChart H.charts ((1 : ℚ_[p]) ⊗ₜ[ℚ] (x : A)) := by
  exact (orderCoordinates_exists H x).choose_spec

/-- The order action in geometric coordinates, reduced modulo the maximal ideal. -/
def orderReduction (H : Dat.CompletedOrderChart) : Dat.order →+* V :=
  (matrixReduction B r).comp (orderCoordinates H)

/-- The prime-local order spans the entire geometric matrix algebra after reduction. -/
theorem orderReduction_span (hu : IsUnramifiedAt v₀ K) :
    Submodule.span k (Set.range (orderReduction B r H)) = ⊤ := by
  let N := Submodule.span k (Set.range (orderReduction B r H))
  have he (x : M) : ∃ y ∈ Dat.completedOrderSpan, padicMatrixChart H.charts y = ι x := by
    refine ⟨(padicMatrixChart H.charts).symm (ι x), ?_, AlgEquiv.apply_symm_apply _ _⟩
    rw [← H.mem_iff, AlgEquiv.apply_symm_apply]
    exact ⟨x, rfl⟩
  rw [← matrixReduction_span B r hu]
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨z, rfl⟩; exact ⟨orderCoordinates H z, rfl⟩)
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x => ?_)
  obtain ⟨y, hy, hx⟩ := he x
  suffices ∃ t : M, ι t = padicMatrixChart H.charts y ∧ matrixReduction B r t ∈ N by
    obtain ⟨t, ht, h⟩ := this
    rwa [← matrixInclusion_injective (ht.trans hx)]
  clear hx
  unfold completedOrderSpan at hy
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨z, hz, rfl⟩ := ha
    exact ⟨orderCoordinates H ⟨z, hz⟩, orderCoordinates_spec H _,
      Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨t, ht, ht'⟩ := hy
    obtain ⟨u, hu, hu'⟩ := hz
    exact ⟨t + u, by rw [map_add, map_add, ht, hu], by rw [map_add]; exact N.add_mem ht' hu'⟩
  | smul a y _ hy =>
    obtain ⟨t, ht, ht'⟩ := hy
    obtain ⟨b, hb⟩ := matrixReduction_smul B r a t
    refine ⟨a • t, ?_, by rw [hb]; exact N.smul_mem b ht'⟩
    rw [map_smul, ht]
    exact (map_smul ((padicMatrixChart H.charts).restrictScalars ℤ_[p]) a y).symm

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
