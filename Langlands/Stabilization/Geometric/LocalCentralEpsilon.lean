import Langlands.Stabilization.Geometric.LocalCentralRepresentatives
import Langlands.Stabilization.Geometric.LocalAlmostEpsilon
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.TestFunctions

/-! # The local maps of Arthur's Proposition 3.1 with a central character -/

noncomputable section
open Filter Topology Set
open scoped Pointwise
open Langlands.HarmonicAnalysis Langlands.HarishChandraSchwartz
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.TraceFormula.Ordinary

set_option autoImplicit false

universe u v w s t l

namespace Langlands.Stabilization.Geometric

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {B : Type v} [AddCommGroup B]

omit [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M] in
/-- A compact set meets only finitely many height fibres. -/
theorem finite_height_image (D : HeightChart M B) {C : Set M} (hC : IsCompact C) :
    (D.height '' C).Finite := by
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have hloc : IsLocallyConstant D.height := D.loc.comp fun a => D.origin + a
  exact (hC.image hloc.continuous).finite_of_discrete

/-- If the height is proper on `Z`, a uniformly smooth function with compact support modulo
`Z` is almost compact: its restriction to each height fibre has compact support. -/
theorem mem_ac_of_hasCompactSupportModulo (D : HeightChart M B) {Z : Subgroup M}
    (hZ : ∀ y : B, IsCompact ((Z : Set M) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {y}))
    {f : M → ℂ} (hK : ∃ K : CompactOpenSubgroup M, IsBiInvariant K.toSubgroup f)
    (hf : HasCompactSupportModulo Z f) : f ∈ D.ac := by
  obtain ⟨C, hC, hfC⟩ := hf
  have hloc : IsLocallyConstant D.height := D.loc.comp fun a => D.origin + a
  refine ⟨hK, fun y => ⟨?_, ?_⟩⟩
  · obtain ⟨K, hfK⟩ := hK
    exact (hloc.comp (point y)).mul (HarishChandraSchwartz.IsBiInvariant.isLocallyConstant hfK)
  · let E : Set M := ⋃ b ∈ D.height '' C,
      (Z : Set M) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {y - b}
    have hE : IsCompact E :=
      (finite_height_image D hC).isCompact_biUnion fun b _ => hZ (y - b)
    show IsCompact (tsupport fun g => point y (D.height g) * f g)
    refine (hE.mul hC).of_isClosed_subset (isClosed_tsupport _) ?_
    intro g hg
    have hg₁ : g ∈ tsupport f := tsupport_mul_subset_right hg
    have hg₂ : D.height g = y := by
      have hsub : tsupport (fun g => point y (D.height g)) ⊆ D.height ⁻¹' {y} :=
        closure_minimal (fun g hg => by
          by_contra h
          exact hg (by simp [point, show D.height g ≠ y from h]))
          (hloc.isClosed_fiber y)
      exact hsub (tsupport_mul_subset_left hg)
    obtain ⟨z, hz, c, hc, rfl⟩ := hfC hg₁
    refine ⟨z, Set.mem_iUnion₂.mpr ⟨D.height c, ⟨c, hc, rfl⟩, hz, ?_⟩, c, hc, rfl⟩
    rw [height_mul_left] at hg₂
    exact eq_sub_of_add_eq' hg₂

/-- Arthur's space \(\mathcal H(M_v,\zeta_v)\) in a height chart: the `ζ⁻¹`-equivariant almost
compact tests with compact support modulo `Z`. -/
def centralCompact (D : HeightChart M B) (Z : Subgroup M) (ζ : Z →* Circle) :
    Submodule ℂ D.ac :=
  centralAc D Z ζ ⊓
    { carrier := {φ | HasCompactSupportModulo Z φ.val}
      zero_mem' := hasCompactSupportModulo_zero
      add_mem' := fun hf hg => hf.add hg
      smul_mem' := fun c _ hf => hf.smul c }

theorem mem_centralCompact {D : HeightChart M B} {Z : Subgroup M} {ζ : Z →* Circle}
    {φ : D.ac} :
    φ ∈ centralCompact D Z ζ ↔ IsEquivariant Z ζ φ.val ∧ HasCompactSupportModulo Z φ.val :=
  Iff.rfl

theorem centralCompact_le_centralAc (D : HeightChart M B) (Z : Subgroup M) (ζ : Z →* Circle) :
    centralCompact D Z ζ ≤ centralAc D Z ζ :=
  inf_le_left

/-- If the height is proper on `Z`, every uniformly smooth `ζ⁻¹`-equivariant function with
compact support modulo `Z` is an element of `centralCompact D Z ζ`. -/
theorem exists_mem_centralCompact (D : HeightChart M B) {Z : Subgroup M} (ζ : Z →* Circle)
    (hZ : ∀ y : B, IsCompact ((Z : Set M) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {y}))
    {f : M → ℂ} (hK : ∃ K : CompactOpenSubgroup M, IsBiInvariant K.toSubgroup f)
    (he : IsEquivariant Z ζ f) (hf : HasCompactSupportModulo Z f) :
    ∃ φ ∈ centralCompact D Z ζ, φ.val = f :=
  ⟨⟨f, mem_ac_of_hasCompactSupportModulo D hZ hK hf⟩, mem_centralCompact.mpr ⟨he, hf⟩, rfl⟩

/-- Multiplication of almost compact tests by a function of the height, as a linear map. -/
def acCutLinear (D : HeightChart M B) (b : B → ℂ) : D.ac →ₗ[ℂ] D.ac :=
  LinearMap.codRestrict D.ac ((D.cut b).comp D.ac.subtype) (cut_mem_ac D b)

theorem acCutLinear_apply (D : HeightChart M B) (b : B → ℂ) (φ : D.ac) :
    acCutLinear D b φ = acCut D b φ :=
  rfl

/-- The cut of an equivariant almost compact test to the heights of one `Z`-orbit is
equivariant and has compact support modulo `Z`. -/
theorem acCut_mem_centralCompact (D : HeightChart M B) (Z : Subgroup M) (ζ : Z →* Circle)
    (y : B) {φ : D.ac} (hφ : φ ∈ centralAc D Z ζ) :
    acCut D ((centralSaturation D Z id {y}).indicator 1) φ ∈ centralCompact D Z ζ := by
  refine mem_centralCompact.mpr ⟨acCut_mem_centralAc D Z ζ _ (isCentralInvariant_indicator D Z
    (add_mem_centralSaturation_iff D Z id {y})) hφ, ?_⟩
  have hloc : IsLocallyConstant D.height := D.loc.comp fun a => D.origin + a
  refine ⟨tsupport φ.val ∩ D.height ⁻¹' {y}, isCompact_tsupport_inter_heightFibre D φ y,
    fun g hg => ?_⟩
  have hg' : g ∈ tsupport fun g =>
      (centralSaturation D Z id {y}).indicator 1 (D.height g) * φ.val g := hg
  have hg₁ : g ∈ tsupport φ.val := tsupport_mul_subset_right hg'
  have hg₂ : D.height g ∈ centralSaturation D Z id {y} := by
    have hcl : IsClosed (D.height ⁻¹' centralSaturation D Z id {y}) :=
      ⟨hloc (centralSaturation D Z id {y})ᶜ⟩
    have hsub : Function.support (fun g =>
        (centralSaturation D Z id {y}).indicator (1 : B → ℂ) (D.height g)) ⊆
        D.height ⁻¹' centralSaturation D Z id {y} :=
      fun g hg => by
        have h : (centralSaturation D Z id {y}).indicator (1 : B → ℂ) (D.height g) ≠ 0 := hg
        show D.height g ∈ centralSaturation D Z id {y}
        exact Set.mem_of_indicator_ne_zero h
    exact closure_minimal hsub hcl (tsupport_mul_subset_left hg')
  obtain ⟨z, hz⟩ := hg₂
  have he : IsEquivariant Z ζ φ.val := hφ
  refine ⟨(z⁻¹ : Z).val, (z⁻¹ : Z).property, z.val * g,
    ⟨mul_mem_tsupport he z hg₁, ?_⟩, ?_⟩
  · rw [mem_preimage, height_mul_left]
    exact hz
  · simp

/-- The part of an equivariant almost compact test on the heights `y + D.linear z`, `z ∈ Z`,
as a test with compact support modulo `Z`. -/
def centralCut (D : HeightChart M B) (Z : Subgroup M) (ζ : Z →* Circle) (y : B) :
    centralAc D Z ζ →ₗ[ℂ] centralCompact D Z ζ :=
  LinearMap.codRestrict (centralCompact D Z ζ)
    ((acCutLinear D ((centralSaturation D Z id {y}).indicator 1)).comp (centralAc D Z ζ).subtype)
    (fun φ => acCut_mem_centralCompact D Z ζ y φ.property)

theorem centralCut_apply (D : HeightChart M B) (Z : Subgroup M) (ζ : Z →* Circle) (y : B)
    (φ : centralAc D Z ζ) :
    (centralCut D Z ζ y φ).val = acCut D ((centralSaturation D Z id {y}).indicator 1) φ.val :=
  rfl

variable {D : HeightChart M B} {ι : Type w}

/-- The orbital test space of `centralCompact D Z ζ`, with the orbital values of the chart at
the classes in `S`. Its quotient stands for \(I(M_v,\zeta_v)\) when every class is a central
translate of one in `S`. -/
abbrev centralCompactTests (O : OrbitalChart D ι) (Z : Subgroup M) (ζ : Z →* Circle)
    (S : Set ι) : Tests.{u,w} where
  Test := centralCompact D Z ζ
  haar := O.haar
  Index := S
  orbital j := (O.almost.orbital j.val).comp (centralCompact D Z ζ).subtype

/-- Central translation of classes: the orbital value of a `ζ⁻¹`-equivariant almost compact
test at `z • i` is `ζ(z)⁻¹` times its value at `i`. -/
def IsCentralTranslation (O : OrbitalChart D ι) (Z : Subgroup M) (ζ : Z →* Circle)
    [SMul Z ι] : Prop :=
  ∀ (z : Z) (i : ι) (φ : centralAc D Z ζ),
    (centralTests O Z ζ).orbital (z • i) φ = (ζ z : ℂ)⁻¹ * (centralTests O Z ζ).orbital i φ

variable {Z : Subgroup M} {ζ : Z →* Circle}

theorem eval_smul [SMul Z ι] {O : OrbitalChart D ι} (hZ : IsCentralTranslation O Z ζ) (z : Z)
    (i : ι) (x : (centralTests O Z ζ).Q) :
    (centralTests O Z ζ).eval (z • i) x = (ζ z : ℂ)⁻¹ * (centralTests O Z ζ).eval i x := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
  exact hZ z i φ

/-- An equivariant almost compact class is determined on a set of classes of which every class
is a central translate. -/
theorem eval_eq_of_forall_mem [SMul Z ι] {O : OrbitalChart D ι}
    (hZ : IsCentralTranslation O Z ζ) {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
    {x : (centralTests O Z ζ).Q} {ψ : ι → ℂ} (hψ : ∀ (z : Z) i, ψ (z • i) = (ζ z : ℂ)⁻¹ * ψ i)
    (hx : ∀ j ∈ S, (centralTests O Z ζ).eval j x = ψ j) (i : ι) :
    (centralTests O Z ζ).eval i x = ψ i := by
  obtain ⟨z, j, hj, rfl⟩ := hS i
  rw [eval_smul hZ, hx j hj, hψ]

/-- The orbital classes of tests with compact support modulo `Z`, as equivariant almost compact
classes, when every class is a central translate of one in `S`. -/
def centralCompactToCentral [SMul Z ι] (O : OrbitalChart D ι) (hZ : IsCentralTranslation O Z ζ)
    {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i) :
    (centralCompactTests O Z ζ S).Q →ₗ[ℂ] (centralTests O Z ζ).Q :=
  (centralCompactTests O Z ζ S).kernel.mapQ (centralTests O Z ζ).kernel
    (Submodule.inclusion (centralCompact_le_centralAc D Z ζ)) (by
      intro φ hφ
      rw [Tests.kernel, Submodule.mem_iInf] at hφ
      rw [Submodule.mem_comap, Tests.kernel, Submodule.mem_iInf]
      intro i
      obtain ⟨z, j, hj, rfl⟩ := hS i
      have h0 : (centralTests O Z ζ).orbital j
          (Submodule.inclusion (centralCompact_le_centralAc D Z ζ) φ) = 0 := hφ ⟨j, hj⟩
      rw [LinearMap.mem_ker, hZ z j, h0, mul_zero])

theorem eval_centralCompactToCentral [SMul Z ι] (O : OrbitalChart D ι)
    (hZ : IsCentralTranslation O Z ζ) {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
    (x : (centralCompactTests O Z ζ S).Q) (j : S) :
    (centralTests O Z ζ).eval j.val (centralCompactToCentral O hZ hS x) =
      (centralCompactTests O Z ζ S).eval j x := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

theorem centralCompactToCentral_injective [SMul Z ι] (O : OrbitalChart D ι)
    (hZ : IsCentralTranslation O Z ζ) {S : Set ι}
    (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i) :
    Function.Injective (centralCompactToCentral O hZ hS) := fun x y h =>
  (orbitalQuotient (centralCompactTests O Z ζ S)).2 _ _ fun j => by
    rw [← eval_centralCompactToCentral O hZ hS x j, ← eval_centralCompactToCentral O hZ hS y j, h]

/-- Multiplying a test by a function of height multiplies each almost compact orbital value by
the value of that function at the height of the orbit. -/
theorem almost_orbital_acCut (O : OrbitalChart D ι) (b : B → ℂ) (φ : D.ac) (i : ι) :
    O.almost.orbital i (acCut D b φ) = b (O.ht i) * O.almost.orbital i φ :=
  eval_classOf_acCut O b φ i

/-- The class of the part of an equivariant almost compact class on the heights
`y + D.linear z`, `z ∈ Z`. It has compact support modulo `Z`. -/
def centralComponent (O : OrbitalChart D ι) (S : Set ι) (y : B) :
    (centralTests O Z ζ).Q →ₗ[ℂ] (centralCompactTests O Z ζ S).Q :=
  (centralTests O Z ζ).kernel.mapQ (centralCompactTests O Z ζ S).kernel (centralCut D Z ζ y) (by
      intro φ hφ
      rw [Tests.kernel, Submodule.mem_iInf] at hφ
      rw [Submodule.mem_comap, Tests.kernel, Submodule.mem_iInf]
      intro j
      have h0 : O.almost.orbital j.val φ.val = 0 := hφ j.val
      change O.almost.orbital j.val (acCut D _ φ.val) = 0
      rw [almost_orbital_acCut, h0, mul_zero])

theorem eval_centralComponent (O : OrbitalChart D ι) (S : Set ι) (y : B)
    (x : (centralTests O Z ζ).Q) (j : S) :
    (centralCompactTests O Z ζ S).eval j (centralComponent O S y x) =
      (centralSaturation D Z id {y}).indicator 1 (O.ht j) * (centralTests O Z ζ).eval j.val x := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
  exact almost_orbital_acCut O _ φ.val j.val

variable {Y : Type s} [TopologicalSpace Y]

/-- Near a class, an equivariant almost compact class agrees with its central component at the
height of that class, when heights factor through a locally constant function of the class. -/
theorem eventually_eval_centralComponent (O : OrbitalChart D ι) (S : Set ι) {p : S → Y}
    {hY : Y → B} (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (x : (centralTests O Z ζ).Q) (c : Y) :
    ∀ᶠ j in classFilter p c, (centralCompactTests O Z ζ S).eval j (centralComponent O S (hY c) x) =
      (centralTests O Z ζ).eval j.val x := by
  have h : ∀ᶠ j in classFilter p c, hY (p j) = hY c := (hloc.eventually_eq c).comap p
  filter_upwards [h] with j hj
  have hmem : hY c ∈ centralSaturation D Z id {hY c} := ⟨1, by simp⟩
  rw [eval_centralComponent, hht, hj, Set.indicator_of_mem hmem, Pi.one_apply, one_mul]

/-- The construction of Arthur, *A stable trace formula III*, Proposition 3.1, with values in
the equivariant almost compact orbital classes. `Φ f` is the regular difference and `κ f` the
almost compact correction `c^E_M(f) - c_M(f)`. The classes in `S` represent all classes
modulo central translation, and `P` presents the tests with compact support modulo `Z` at
the classes in `S`. -/
theorem centralEpsilon_construction [SMul Z ι] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] (O : OrbitalChart D ι) (hZ : IsCentralTranslation O Z ζ)
    {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i) {p : S → Y}
    (P : OrbitalSpace (centralCompactTests O Z ζ S) p)
    {hY : Y → B} (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests (centralCompactTests O Z ζ S) (classFilter p c)))
    (g : Y → Dist (centralCompactTests O Z ζ S) →ₗ[ℂ] Dist (centralCompactTests O Z ζ S))
    (hg : ∀ c, IsGerm (centralCompactTests O Z ζ S) (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (hΦ : ∀ f (z : Z) i, Φ f (z • i) = (ζ z : ℂ)⁻¹ * Φ f i)
    (κ : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (δ : ∀ c, H → geometricAt (centralCompactTests O Z ζ S) (classFilter p c) →ₗ[ℂ] ℂ)
    (expansion : ∀ f c, ∀ᶠ j in classFilter p c, Φ f j.val = δ c f (germAt (hg c) j))
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ j : S, Φ f j.val + (centralTests O Z ζ).eval j.val (κ f) ≠ 0 → p j ∈ K) :
    (∃! ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, ∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) ∧
    ∀ ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, (∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) →
      (∀ f, ε f + κ f ∈ LinearMap.range (centralCompactToCentral O hZ hS)) ∧
      ∀ f c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
        τ.1 (centralComponent O S (hY c) (ε f)) = δ c f τ := by
  let Φ₀ : H →ₗ[ℂ] (S → ℂ) := LinearMap.pi (fun j : S => LinearMap.proj j.val) ∘ₗ Φ
  let κ₀ : H →ₗ[ℂ] (S → ℂ) :=
    LinearMap.pi (fun j : S => (centralTests O Z ζ).eval j.val) ∘ₗ κ
  obtain ⟨⟨cε, hcε, -⟩, hsing⟩ := epsilon_construction P hfin g hg Φ₀ κ₀ δ expansion
    (fun f c => ⟨centralComponent O S (hY c) (κ f),
      eventually_eval_centralComponent O S hloc hht (κ f) c⟩) bounded
  have hinc : ∀ f i, (centralTests O Z ζ).eval i (centralCompactToCentral O hZ hS (cε f)) =
      Φ f i + (centralTests O Z ζ).eval i (κ f) := fun f =>
    eval_eq_of_forall_mem hZ hS (fun z i => by rw [hΦ, eval_smul hZ, mul_add])
      (fun j hj => (eval_centralCompactToCentral O hZ hS (cε f) ⟨j, hj⟩).trans (hcε f ⟨j, hj⟩))
  have key : ∀ ε : H →ₗ[ℂ] (centralTests O Z ζ).Q,
      (∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) →
      ∀ f, ε f + κ f = centralCompactToCentral O hZ hS (cε f) := fun ε hε f =>
    (orbitalQuotient (centralTests O Z ζ)).2 _ _ fun i => by rw [map_add, hε, hinc]
  refine ⟨⟨centralCompactToCentral O hZ hS ∘ₗ cε - κ, fun f i => ?_, fun ε hε => ?_⟩,
    fun ε hε => ⟨fun f => ⟨cε f, (key ε hε f).symm⟩, ?_⟩⟩
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hinc, add_sub_cancel_right]
  · ext f
    rw [LinearMap.sub_apply, LinearMap.comp_apply, ← key ε hε f, add_sub_cancel_right]
  · intro f c τ
    refine hsing f c _ ?_ τ
    filter_upwards [eventually_eval_centralComponent O S hloc hht (ε f) c] with j hj
    exact hj.trans (hε f j)

/-- Vanishing on a chosen set of elements of each local dual, read on the central component at
each class: the cuspidality of an equivariant almost compact class. -/
def IsCentralCuspidalOn (O : OrbitalChart D ι) (S : Set ι) {p : S → Y} (hY : Y → B)
    (Ind : ∀ c : Y, Set (geometricAt (centralCompactTests O Z ζ S) (classFilter p c)))
    (x : (centralTests O Z ζ).Q) : Prop :=
  ∀ c, ∀ τ ∈ Ind c, τ.1 (centralComponent O S (hY c) x) = 0

/-- Cuspidality by descent (Arthur, *A stable trace formula III*, p. 34), for equivariant
classes. Suppose that at every chosen element the singular difference is a sum over Levi
subgroups of coefficients times differences, that the coefficient of the top Levi vanishes,
and that the differences of the proper Levi subgroups vanish. Then the class is cuspidal. -/
theorem isCentralCuspidalOn_of_descent (O : OrbitalChart D ι) (S : Set ι) {p : S → Y}
    {hY : Y → B}
    {Ind : ∀ c : Y, Set (geometricAt (centralCompactTests O Z ζ S) (classFilter p c))}
    {H : Type t} (δ : ∀ c, H → geometricAt (centralCompactTests O Z ζ S) (classFilter p c) →ₗ[ℂ] ℂ)
    (x : (centralTests O Z ζ).Q) (f : H)
    (hsing : ∀ c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
      τ.1 (centralComponent O S (hY c) x) = δ c f τ)
    {𝓛 : Type l} [Fintype 𝓛] (top : 𝓛)
    (d Iε I : ∀ c, geometricAt (centralCompactTests O Z ζ S) (classFilter p c) → 𝓛 → ℂ)
    (descent : ∀ c, ∀ τ ∈ Ind c, δ c f τ = ∑ L, d c τ L * (Iε c τ L - I c τ L))
    (coeff : ∀ c, ∀ τ ∈ Ind c, d c τ top = 0)
    (induction : ∀ c, ∀ τ ∈ Ind c, ∀ L, L ≠ top → Iε c τ L = I c τ L) :
    IsCentralCuspidalOn O S hY Ind x := by
  intro c τ hτ
  rw [hsing, descent c τ hτ]
  refine Finset.sum_eq_zero fun L _ => ?_
  by_cases hL : L = top
  · rw [hL, coeff c τ hτ, zero_mul]
  · rw [induction c τ hτ L hL, sub_self, mul_zero]

end Langlands.Stabilization.Geometric
