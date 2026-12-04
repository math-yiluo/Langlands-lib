import Langlands.AbelianScheme.ComplexHomAlgebraicityStatement
import Langlands.AbelianScheme.ComplexPointClosure
import Langlands.AbelianScheme.ComplexRatioTangent
import Langlands.AbelianScheme.AlgebraicallyClosedProjectivityProof
import Langlands.AbelianScheme.ProductAbelianScheme
import Langlands.AbelianScheme.HomTorsionRestriction
import Langlands.AbelianScheme.SurjectiveHomQuasiSectionProof
import Langlands.GroupScheme.Torus.InducedProducts
import Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension

/-! # Algebraicity of period-preserving linear maps of complex exponentials

Let `EA` and `EB` be complex exponentials of abelian schemes `A` and `B` over `Spec ℂ`, and
let `f` be a complex linear map of the covering spaces carrying periods to periods. The graph
map `x ↦ (exp_A x, exp_B (f x))` into `A × B` is a continuous homomorphism, periodic for the
period lattice of `A`. The identity component `H` of the Zariski closure of its image is an
abelian scheme. A Schwarz-lemma dimension count in a projective embedding of `A × B` bounds
the dimension of `H` by that of `A`; a countability argument then shows that the complex
points of `H` are exactly the points of the graph. Hence the first projection `H ⟶ A` is
surjective; a quasi-section of it and the second projection give a homomorphism inducing
`n • f`, and dividing by `n` on torsion yields the homomorphism inducing `f`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Langlands.AbelianScheme.complexPointTopology

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry Langlands.Analysis.SeveralComplex

namespace ComplexHomAlgebraicity

section PointMaps

variable {A B C : AbelianScheme ComplexBase}

/-- Evaluation at a complex point, as an additive map on homomorphisms. -/
def pointEval (p : ComplexPoints A) : (A ⟶ B) →+ ComplexPoints B :=
  GroupScheme.evalHom A.toGrp B.toGrp _ p.toMul

theorem pointEval_apply (p : ComplexPoints A) (g : A ⟶ B) :
    pointEval p g = complexPointMap g p :=
  rfl

theorem complexPointMap_add (g g' : A ⟶ B) (p : ComplexPoints A) :
    complexPointMap (g + g') p = complexPointMap g p + complexPointMap g' p :=
  map_add (pointEval p) g g'

theorem complexPointMap_zero (p : ComplexPoints A) : complexPointMap (0 : A ⟶ B) p = 0 :=
  map_zero (pointEval (B := B) p)

theorem complexPointMap_nsmul (k : ℕ) (g : A ⟶ B) (p : ComplexPoints A) :
    complexPointMap (k • g) p = k • complexPointMap g p :=
  map_nsmul (pointEval p) k g

theorem complexPointMap_id (p : ComplexPoints A) : complexPointMap (𝟙 A) p = p :=
  congrArg Additive.ofMul (Category.comp_id p.toMul)

theorem complexPointMap_comp (g : A ⟶ B) (h : B ⟶ C) (p : ComplexPoints A) :
    complexPointMap (g ≫ h) p = complexPointMap h (complexPointMap g p) :=
  congrArg Additive.ofMul
    (Category.assoc p.toMul (groupHom g).hom.hom (groupHom h).hom.hom).symm

end PointMaps

section Product

variable (A B : AbelianScheme ComplexBase)

/-- The first-factor inclusion into the product abelian scheme. -/
abbrev inl : A ⟶ AbelianScheme.prod A B :=
  CommGroupScheme.prodInl A.toCommGroupScheme B.toCommGroupScheme

/-- The second-factor inclusion into the product abelian scheme. -/
abbrev inr : B ⟶ AbelianScheme.prod A B :=
  CommGroupScheme.prodInr A.toCommGroupScheme B.toCommGroupScheme

/-- The first projection of the product abelian scheme. -/
abbrev fst : AbelianScheme.prod A B ⟶ A :=
  CommGroupScheme.prodFst A.toCommGroupScheme B.toCommGroupScheme

/-- The second projection of the product abelian scheme. -/
abbrev snd : AbelianScheme.prod A B ⟶ B :=
  CommGroupScheme.prodSnd A.toCommGroupScheme B.toCommGroupScheme

theorem inl_fst : inl A B ≫ fst A B = 𝟙 A :=
  CommGroupScheme.prodInl_fst _ _

theorem inl_snd : inl A B ≫ snd A B = 0 :=
  CommGroupScheme.prodInl_snd _ _

theorem inr_fst : inr A B ≫ fst A B = 0 :=
  CommGroupScheme.prodInr_fst _ _

theorem inr_snd : inr A B ≫ snd A B = 𝟙 B :=
  CommGroupScheme.prodInr_snd _ _

end Product

/-- A complex linear map with countable range is zero. -/
theorem linearMap_eq_zero_of_countable {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) (h : (Set.range T).Countable) : T = 0 := by
  ext v
  by_contra hv
  have hinj : Function.Injective (fun z : ℂ => z • T v) := smul_left_injective ℂ hv
  have hc : (Set.univ : Set ℂ).Countable := by
    refine Set.MapsTo.countable_of_injOn (f := fun z : ℂ => z • T v) (t := Set.range T) ?_
      hinj.injOn h
    intro z _
    exact ⟨z • v, map_smul T z v⟩
  exact not_countable_complex hc

/-- A map on the covering space that is periodic for the period lattice takes all its values
on a compact set. -/
theorem exists_compact_of_periodic {A : AbelianScheme ComplexBase} (E : ComplexExponential A)
    {Y : Type*} (σ : (Fin E.dimension → ℂ) → Y)
    (hσ : ∀ z w, w ∈ E.periodLattice → σ (z + w) = σ z) :
    ∃ K : Set (Fin E.dimension → ℂ), IsCompact K ∧ ∀ z, ∃ z' ∈ K, σ z' = σ z := by
  have := ZLattice.module_free ℝ E.periodLattice
  let b := Module.Free.chooseBasis ℤ E.periodLattice
  refine ⟨(b.ofZLatticeBasis ℝ).parallelepiped, (b.ofZLatticeBasis ℝ).parallelepiped.isCompact,
    fun x => ?_⟩
  let x' : E.periodLattice := b.repr.symm (Finsupp.equivFunOnFinite.symm
    fun i ↦ ⌊(b.ofZLatticeBasis ℝ).repr x i⌋)
  refine ⟨x + (- x'), ?_, hσ _ _ (- x').2⟩
  simp [parallelepiped_basis_eq, x', Int.floor_le, Int.lt_floor_add_one, le_of_lt,
    add_comm (1 : ℝ)]

/-- The exponential system chosen once and for all. -/
def system : ComplexExponentialSystem :=
  Classical.choice complexExponentialStatement

theorem exp_coordinateDifferential {A B : AbelianScheme ComplexBase} (g : A ⟶ B)
    (x : Fin (system.obj A).dimension → ℂ) :
    (system.obj B).exp (system.coordinateDifferential g x) =
      complexPointMap g ((system.obj A).exp x) :=
  system.naturality g x

/-- The complex linear comparison of an arbitrary exponential with the chosen one. -/
def comparison {A : AbelianScheme ComplexBase} (E : ComplexExponential A) :
    (Fin E.dimension → ℂ) →ₗ[ℂ] (Fin (system.obj A).dimension → ℂ) :=
  (system.obj A).liftLinear E.exp E.quotient.continuous fun U a hx => E.analyticAt 0 U a hx

theorem exp_comparison {A : AbelianScheme ComplexBase} (E : ComplexExponential A)
    (x : Fin E.dimension → ℂ) : (system.obj A).exp (comparison E x) = E.exp x :=
  (system.obj A).exp_liftLinear _ _ _ x

section Graph

variable {A B : AbelianScheme ComplexBase} (EA : ComplexExponential A)
  (EB : ComplexExponential B) (f : (Fin EA.dimension → ℂ) →ₗ[ℂ] (Fin EB.dimension → ℂ))

/-- The graph of `f`, in the coordinates of the chosen exponential of `A × B`. -/
def graphLinear :
    (Fin EA.dimension → ℂ) →ₗ[ℂ] (Fin (system.obj (AbelianScheme.prod A B)).dimension → ℂ) :=
  (system.coordinateDifferential (inl A B)).comp (comparison EA) +
    ((system.coordinateDifferential (inr A B)).comp (comparison EB)).comp f

/-- The graph map `x ↦ (exp_A x, exp_B (f x))` into the complex points of `A × B`. -/
def graph : (Fin EA.dimension → ℂ) →+ ComplexPoints (AbelianScheme.prod A B) :=
  (system.obj (AbelianScheme.prod A B)).exp.comp (graphLinear EA EB f).toAddMonoidHom

theorem graph_apply (x : Fin EA.dimension → ℂ) :
    graph EA EB f x =
      complexPointMap (inl A B) (EA.exp x) + complexPointMap (inr A B) (EB.exp (f x)) := by
  change (system.obj (AbelianScheme.prod A B)).exp
    (system.coordinateDifferential (inl A B) (comparison EA x) +
      system.coordinateDifferential (inr A B) (comparison EB (f x))) = _
  rw [map_add, exp_coordinateDifferential, exp_coordinateDifferential, exp_comparison,
    exp_comparison]

theorem fst_graph (x : Fin EA.dimension → ℂ) :
    complexPointMap (fst A B) (graph EA EB f x) = EA.exp x := by
  rw [graph_apply, map_add, ← complexPointMap_comp, ← complexPointMap_comp, inl_fst, inr_fst,
    complexPointMap_id, complexPointMap_zero, add_zero]

theorem snd_graph (x : Fin EA.dimension → ℂ) :
    complexPointMap (snd A B) (graph EA EB f x) = EB.exp (f x) := by
  rw [graph_apply, map_add, ← complexPointMap_comp, ← complexPointMap_comp, inl_snd, inr_snd,
    complexPointMap_id, complexPointMap_zero, zero_add]

theorem continuous_graph : Continuous (graph EA EB f) :=
  (system.obj (AbelianScheme.prod A B)).quotient.continuous.comp
    (graphLinear EA EB f).continuous_of_finiteDimensional

theorem graph_periodic (hf : ∀ x ∈ EA.periodLattice, f x ∈ EB.periodLattice)
    (z w : Fin EA.dimension → ℂ) (hw : w ∈ EA.periodLattice) :
    graph EA EB f (z + w) = graph EA EB f z := by
  have h1 : EA.exp w = 0 := hw
  have h2 : EB.exp (f w) = 0 := hf w hw
  rw [map_add, graph_apply EA EB f w, h1, h2, map_zero, map_zero, add_zero, add_zero]

/-- The graph is injective on the covering space. -/
theorem graphLinear_injective : Function.Injective (graphLinear EA EB f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply eq_zero_of_forall_real_smul_mem EA.periodLattice
  intro t
  have h : graphLinear EA EB f ((t : ℂ) • v) = 0 := by rw [map_smul, hv, smul_zero]
  have h2 : EA.exp ((t : ℂ) • v) = 0 := by
    rw [← fst_graph EA EB f]
    change complexPointMap (fst A B)
      ((system.obj (AbelianScheme.prod A B)).exp (graphLinear EA EB f ((t : ℂ) • v))) = 0
    rw [h, map_zero, map_zero]
  rw [← Complex.coe_smul]
  exact h2

/-- **Dimension bound.** The identity component `H` of the Zariski closure of the graph is an
abelian scheme with a closed immersion into `A × B` through which the graph factors, and its
dimension is at most that of `A`. -/
theorem exists_closure_dimension_le (hf : ∀ x ∈ EA.periodLattice, f x ∈ EB.periodLattice) :
    ∃ (H : AbelianScheme ComplexBase) (J : H ⟶ AbelianScheme.prod A B),
      (∀ x, ∃ p, complexPointMap J p = graph EA EB f x) ∧
        (system.obj H).dimension ≤ EA.dimension := by
  obtain ⟨H, J, hJ, hlift, hclos⟩ :=
    ComplexPointClosure.exists_closure (graph EA EB f) (continuous_graph EA EB f)
  refine ⟨H, J, hlift, ?_⟩
  obtain ⟨N, e, hci, he⟩ := GroupScheme.algebraicallyClosedProjectivity ℂ
    (AbelianScheme.prod A B).toGrp inferInstance inferInstance inferInstance
  have := hci
  have := hJ
  let Φ := ComplexProjectiveRatios.ratioSystem e he
  let EH := system.obj H
  have he' := ComplexProjectiveRatios.hom_comp_toSpec e he J
  let Φ' := ComplexProjectiveRatios.ratioSystem (hom J ≫ e) he'
  obtain ⟨j₀, hj₀⟩ := Φ'.exists_mem_chart (EH.exp 0)
  have hu : (1 : GroupScheme.rationalPoints H.toGrp).left (IsLocalRing.closedPoint ℂ) ∈
      (hom J ≫ e) ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j₀ := by
    have h := (ComplexProjectiveRatios.mem_chart_iff (hom J ≫ e) he' _ j₀).mp hj₀
    rwa [map_zero] at h
  have hratio : ∀ i, (fun w => Φ.ratio j₀ i (complexPointMap J (EH.exp w))) =
      fun w => Φ'.ratio j₀ i (EH.exp w) := fun i =>
    funext fun w => ComplexProjectiveRatios.ratio_complexPointMap e he J j₀ i _
  obtain ⟨K, hK, hper⟩ := exists_compact_of_periodic EA (graph EA EB f)
    (graph_periodic EA EB f hf)
  refine Φ.le_of_vanishing_le (graph EA EB f)
    (fun j => (ComplexProjectiveRatios.isOpen_chart e he j).preimage (continuous_graph EA EB f))
    (fun j i z hz => ?_) hK hper (fun w => complexPointMap J (EH.exp w)) 0 j₀ ?_ (fun i => ?_)
    (fun v hv => ?_) ?_
  · have h := ComplexProjectiveRatios.analyticAt_ratio_exp e he
      (system.obj (AbelianScheme.prod A B)) i hz
    exact AnalyticAt.comp (f := (graphLinear EA EB f).toContinuousLinearMap) h
      ((graphLinear EA EB f).toContinuousLinearMap.analyticAt z)
  · exact (ComplexProjectiveRatios.eventually_exp_mem_chart (hom J ≫ e) he' EH hj₀).mono
      fun w hw => (ComplexProjectiveRatios.mem_chart_complexPointMap e he J j₀ _).mpr hw
  · rw [hratio i]
    exact ComplexProjectiveRatios.analyticAt_ratio_exp (hom J ≫ e) he' EH i hj₀
  · have hv' : ∀ i, fderiv ℂ (fun w => Φ'.ratio j₀ i (EH.exp w)) 0 v = 0 := fun i => by
      rw [← hratio i]
      exact hv i
    exact ComplexProjectiveRatios.eq_zero_of_fderiv_ratio_exp (hom J ≫ e) he' EH hu v hv'
  · intro k P hP hPσ
    rintro _ ⟨w, rfl⟩ j hj
    exact ComplexProjectiveRatios.mem_vanishing_of_mem_closure e he hP hPσ _ (hclos _) _ rfl
      j hj

/-- **The closure is the graph.** If the graph factors through `J : H ⟶ A × B` and the
dimension of `H` is at most that of `A`, then every complex point of `H` maps into the graph. -/
theorem forall_exists_graph {H : AbelianScheme ComplexBase} (J : H ⟶ AbelianScheme.prod A B)
    (hlift : ∀ x, ∃ p, complexPointMap J p = graph EA EB f x)
    (hdim : (system.obj H).dimension ≤ EA.dimension) (p : ComplexPoints H) :
    ∃ x, complexPointMap J p = graph EA EB f x := by
  set E := system.obj (AbelianScheme.prod A B)
  set M := graphLinear EA EB f
  set D := system.coordinateDifferential J
  have hD : ∀ w, complexPointMap J ((system.obj H).exp w) = E.exp (D w) := fun w =>
    (exp_coordinateDifferential J w).symm
  have hle : LinearMap.range M ≤ LinearMap.range D := by
    let T := (LinearMap.range D).mkQ ∘ₗ M
    have hsub : Set.range T ⊆ Set.range fun l : E.periodLattice =>
        (LinearMap.range D).mkQ (l : Fin E.dimension → ℂ) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨q, hq⟩ := hlift x
      obtain ⟨w, rfl⟩ := (system.obj H).quotient.surjective q
      refine ⟨⟨M x - D w, ?_⟩, ?_⟩
      · change E.exp (M x - D w) = 0
        rw [map_sub, ← hD, hq]
        exact sub_self _
      · change (LinearMap.range D).mkQ (M x - D w) = (LinearMap.range D).mkQ (M x)
        have h0 : (LinearMap.range D).mkQ (D w) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self D w)
        rw [map_sub, h0, sub_zero]
    have hT : T = 0 :=
      linearMap_eq_zero_of_countable T ((Set.countable_range _).mono hsub)
    rintro _ ⟨x, rfl⟩
    have h := LinearMap.congr_fun hT x
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  have heq : LinearMap.range M = LinearMap.range D := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [LinearMap.finrank_range_of_inj (graphLinear_injective EA EB f), Module.finrank_fin_fun]
    refine (LinearMap.finrank_range_le D).trans ?_
    rw [Module.finrank_fin_fun]
    exact hdim
  obtain ⟨w, rfl⟩ := (system.obj H).quotient.surjective p
  obtain ⟨x, hx⟩ : D w ∈ LinearMap.range M := heq ▸ LinearMap.mem_range_self D w
  refine ⟨x, ?_⟩
  rw [hD, ← hx]
  rfl

end Graph

end ComplexHomAlgebraicity

open ComplexHomAlgebraicity in
/-- **Algebraicity of complex homomorphisms.** A complex linear map of the covering spaces of
two complex exponentials that carries periods to periods is induced on complex points by an
algebraic homomorphism. -/
theorem complexHomAlgebraicity : ComplexHomAlgebraicityStatement := by
  intro A B EA EB f hf
  obtain ⟨H, J, hlift, hdim⟩ := exists_closure_dimension_le EA EB f hf
  have hall := forall_exists_graph EA EB f J hlift hdim
  let π : H ⟶ A := J ≫ fst A B
  have hπ : Function.Surjective (complexPointMap π) := by
    intro a
    obtain ⟨x, rfl⟩ := EA.quotient.surjective a
    obtain ⟨p, hp⟩ := hlift x
    exact ⟨p, by rw [complexPointMap_comp, hp, fst_graph]⟩
  obtain ⟨σ, n, hn, hσ⟩ := surjectiveHomQuasiSection ℂ H A π
    (ComplexPointClosure.surjective_of_complexPointMap π hπ)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiv : ∀ {d : ℕ} (v : Fin d → ℂ), n • ((n : ℂ)⁻¹ • v) = v := fun v => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  let g' : A ⟶ B := σ ≫ J ≫ snd A B
  have hg' : ∀ x, complexPointMap g' (EA.exp x) = EB.exp (n • f x) := by
    intro x
    obtain ⟨y, hy⟩ := hall (complexPointMap σ (EA.exp x))
    have h1 : EA.exp y = EA.exp (n • x) := by
      rw [← fst_graph EA EB f y, ← hy, ← complexPointMap_comp, ← complexPointMap_comp]
      change complexPointMap (σ ≫ π) _ = _
      rw [hσ, complexPointMap_nsmul, complexPointMap_id, map_nsmul]
    have h2 : y - n • x ∈ EA.periodLattice := by
      change EA.exp (y - n • x) = 0
      rw [map_sub, h1, sub_self]
    have h3 : EB.exp (f (y - n • x)) = 0 := hf _ h2
    rw [map_sub, map_nsmul, map_sub, sub_eq_zero] at h3
    rw [complexPointMap_comp, complexPointMap_comp, hy, snd_graph, h3]
  have hker : homTorsionRestriction (A := A) (B := B) (Over.mk (𝟙 _)) n g' = 0 := by
    funext t
    obtain ⟨v, rfl⟩ := EA.periodTorsionMap_surjective n hn t
    apply GroupScheme.Tate.toSection_injective B.toGrp complexTest n
    change complexPointMap g' (EA.exp ((n : ℂ)⁻¹ • (v : Fin EA.dimension → ℂ))) = 0
    rw [hg', ← map_nsmul, hdiv]
    exact hf _ v.property
  have hmem : g' ∈ LinearMap.ker (homTorsionRestriction (A := A) (B := B) (Over.mk (𝟙 _)) n) :=
    hker
  rw [homTorsionRestriction_ker A B n hn] at hmem
  obtain ⟨g, hg⟩ := hmem
  simp only [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul] at hg
  refine ⟨g, fun x => ?_⟩
  have hx : EA.exp x = n • EA.exp ((n : ℂ)⁻¹ • x) := by
    rw [← map_nsmul, hdiv]
  rw [hx, map_nsmul, ← complexPointMap_nsmul, hg, hg', ← map_nsmul, hdiv]

end Langlands.AbelianScheme
