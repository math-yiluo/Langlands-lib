import Langlands.Endoscopy.LieKernel.WeylCartanFacts
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.TraceFormula.OpenSubgroupOrbitalIntegral

/-! # Fibres and images of the orbit maps of the Cartans of a rational Lie algebra -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.WeylFibres

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
open scoped Langlands.Endoscopy.LieKernel.Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The orbit map `(Z, T g) ↦ g⁻¹ • Z` of the Cartan of a regular point `x`, on the
product of the Cartan with the left coset space of the torus of `x`. It is well defined
because the torus fixes its Cartan pointwise. -/
def orb {x : Space G} (hx : Regular G x) (p : Cartan G x × LeftQuotient (torus G x)) :
    Space G :=
  descend (torus G x) (fun g => g⁻¹ • p.1.val) (fun t g => by
    rw [mul_inv_rev, mul_smul,
      WeylCartanFacts.smul_eq_of_mem_cartan hx ((torus G x).inv_mem t.property) p.1.property])
    p.2

theorem orb_mk {x : Space G} (hx : Regular G x) (z : Cartan G x) (g : rationalPoints G) :
    orb hx (z, Quotient.mk _ g) = g⁻¹ • z.val := rfl

theorem orb_leftQuotientMap {x : Space G} (hx : Regular G x) (z : Cartan G x)
    (g : rationalPoints G) : orb hx (z, leftQuotientMap (torus G x) g) = g⁻¹ • z.val := rfl

/-- The orbit map is continuous. -/
theorem continuous_orb {x : Space G} (hx : Regular G x) : Continuous (orb hx) := by
  have := adjoint_continuous G
  have hq : IsOpenQuotientMap
      (Prod.map (id : Cartan G x → Cartan G x) (leftQuotientMap (torus G x))) :=
    IsOpenQuotientMap.id.prodMap (leftQuotient_isOpenQuotientMap _)
  rw [← hq.continuous_comp_iff]
  have h : orb hx ∘ Prod.map id (leftQuotientMap (torus G x)) =
      fun p : Cartan G x × rationalPoints G => p.2⁻¹ • p.1.val := by
    funext p
    rfl
  rw [h]
  exact (continuous_snd.inv).smul (continuous_subtype_val.comp continuous_fst)

/-- The orbit map is measurable. -/
theorem measurable_orb {x : Space G} (hx : Regular G x) : Measurable (orb hx) := by
  have : SecondCountableTopology (Space G) :=
    HarmonicAnalysis.secondCountableTopology_of_finiteDimensional F _
  have : SecondCountableTopology (Cartan G x) := TopologicalSpace.Subtype.secondCountableTopology _
  have : OpensMeasurableSpace (Cartan G x × LeftQuotient (torus G x)) :=
    Prod.opensMeasurableSpace
  exact (continuous_orb hx).measurable

/-- The points of the Cartan of `x` whose own Cartan is the Cartan of `x`. -/
def generic (x : Space G) : Set (Cartan G x) := {z | Cartan G z.val = Cartan G x}

/-- For `z` in the Cartan of a regular point `x`, the Cartan of `z` is the Cartan of `x`
exactly when `ad z` is injective on the range of `ad x`. -/
theorem cartan_eq_iff {x z : Space G} (hx : Regular G x) (hz : z ∈ Cartan G x) :
    Cartan G z = Cartan G x ↔
      ∀ q ∈ LinearMap.range (LieAlgebra.ad F (Space G) x), ⁅z, q⁆ = 0 → q = 0 := by
  have hc := WeylCartanFacts.isCompl_cartan_range hx
  constructor
  · intro h q hq hzq
    have hqx : q ∈ Cartan G x := by
      rw [← h]
      exact OrbitMeasuresProof.mem_cartan.mpr hzq
    exact (Submodule.disjoint_def.mp hc.disjoint) q hqx hq
  · intro h
    apply le_antisymm
    · intro v hv
      have hv' : v ∈ Cartan G x ⊔ LinearMap.range (LieAlgebra.ad F (Space G) x) := by
        rw [hc.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨a, ha, q, hq, rfl⟩ := Submodule.mem_sup.mp hv'
      have hza : ⁅z, a⁆ = 0 := WeylCartanFacts.lie_eq_zero_of_mem_cartan hx hz ha
      have hzq : ⁅z, q⁆ = 0 := by
        have h1 := OrbitMeasuresProof.mem_cartan.mp hv
        rwa [lie_add, hza, zero_add] at h1
      rw [h q hq hzq, add_zero]
      exact ha
    · intro v hv
      exact OrbitMeasuresProof.mem_cartan.mpr (WeylCartanFacts.lie_eq_zero_of_mem_cartan hx hz hv)

/-- The generic points of the Cartan of a regular point form an open set: they are the points
where the determinant of `ad z` on the range of `ad x` does not vanish. -/
theorem isOpen_generic {x : Space G} (hx : Regular G x) : IsOpen (generic x) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have hc := WeylCartanFacts.isCompl_cartan_range hx
  let Q := LinearMap.range (LieAlgebra.ad F (Space G) x)
  let π : Space G →ₗ[F] Q := Q.projectionOnto (Cartan G x) hc.symm
  let b := Module.finBasis F Q
  let A : Space G → Module.End F Q := fun v => π ∘ₗ LieAlgebra.ad F (Space G) v ∘ₗ Q.subtype
  have hAz : ∀ z ∈ Cartan G x, ∀ q : Q, A z q = 0 ↔ ⁅z, (q : Space G)⁆ = 0 := by
    intro z hz q
    have hzx : ⁅z, x⁆ = 0 := by
      rw [← lie_skew, OrbitMeasuresProof.mem_cartan.mp hz, neg_zero]
    have hm : ⁅z, (q : Space G)⁆ ∈ Q := WeylLinear.lie_mem_range hzx q.property
    change π ⁅z, (q : Space G)⁆ = 0 ↔ _
    rw [Submodule.projectionOnto_apply_of_mem_left hc.symm hm]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hset : generic x =
      (fun z : Cartan G x => (LinearMap.toMatrix b b (A z.val)).det) ⁻¹' {0}ᶜ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_singleton_iff]
    rw [LinearMap.det_toMatrix, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
      LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    change Cartan G z.val = Cartan G x ↔ _
    rw [cartan_eq_iff hx z.property]
    constructor
    · intro h q hq
      exact Subtype.ext (h q q.property ((hAz z.val z.property q).mp hq))
    · intro h q hq hzq
      exact congrArg Subtype.val (h ⟨q, hq⟩ ((hAz z.val z.property ⟨q, hq⟩).mpr hzq))
  have hcont : Continuous fun v : Space G => LinearMap.toMatrix b b (A v) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hl : (fun v : Space G => LinearMap.toMatrix b b (A v) i j) =
        ⇑(b.coord i ∘ₗ π ∘ₗ (-LieAlgebra.ad F (Space G) (b j : Space G))) := by
      funext v
      rw [LinearMap.toMatrix_apply]
      simp only [A, LinearMap.comp_apply, LinearMap.neg_apply, LieAlgebra.ad_apply, lie_skew,
        Module.Basis.coord_apply, Submodule.subtype_apply]
    rw [hl]
    exact IsModuleTopology.continuous_of_linearMap _
  rw [hset]
  exact isOpen_compl_singleton.preimage ((hcont.comp continuous_subtype_val).matrix_det)

omit [CharZero F] in
/-- The left coset space of the torus of a point is second countable. -/
theorem secondCountableTopology_leftQuotient (x : Space G) :
    SecondCountableTopology (LeftQuotient (torus G x)) :=
  TraceFormula.leftQuotient_secondCountableTopology (torus G x)

/-- The image of the generic points under the orbit map is measurable, being σ-compact. -/
theorem measurableSet_image {x : Space G} (hx : Regular G x) :
    MeasurableSet (orb hx '' (generic x ×ˢ Set.univ)) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hfd : IsFiniteDimensionalOverLocalField F (Cartan G x) := ⟨inferInstance, inferInstance⟩
  have := IsFiniteDimensionalOverLocalField.locallyCompactSpace (h := hfd)
  have := IsFiniteDimensionalOverLocalField.secondCountableTopology (h := hfd)
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := leftQuotient_locallyCompactSpace (torus G x)
  have := secondCountableTopology_leftQuotient x
  have : T2Space (Space G) := (CartanExponentialProof.lie_top (G := G)).1
  have hU : IsOpen (generic x ×ˢ (Set.univ : Set (LeftQuotient (torus G x)))) :=
    (isOpen_generic hx).prod isOpen_univ
  have := hU.locallyCompactSpace
  have hs : IsSigmaCompact (generic x ×ˢ (Set.univ : Set (LeftQuotient (torus G x)))) := by
    have h := (isSigmaCompact_univ (X := ↥(generic x ×ˢ
      (Set.univ : Set (LeftQuotient (torus G x)))))).image continuous_subtype_val
    rwa [Set.image_univ, Subtype.range_coe] at h
  obtain ⟨K, hK, hKU⟩ := hs.image (continuous_orb hx)
  rw [← hKU]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- The normalizer of the torus of a regular point preserves its Cartan. -/
theorem smul_mem_cartan_of_mem_normalizer {x : Space G} (hx : Regular G x)
    {n : rationalPoints G} (hn : n ∈ Subgroup.normalizer (torus G x : Set (rationalPoints G)))
    {v : Space G} (hv : v ∈ Cartan G x) : n • v ∈ Cartan G x := by
  have hle : torus G x ≤ torus G (n⁻¹ • x) := fun t ht => by
    rw [WeylCartanFacts.mem_torus_smul, inv_inv]
    exact (Subgroup.mem_set_normalizer_iff.mp hn t).mp ht
  have h := OrbitMeasuresProof.cartan_le hx hle hv
  rwa [WeylCartanFacts.mem_cartan_smul, inv_inv] at h

theorem smul_mem_cartan_iff_of_mem_normalizer {x : Space G} (hx : Regular G x)
    {n : rationalPoints G} (hn : n ∈ Subgroup.normalizer (torus G x : Set (rationalPoints G)))
    (v : Space G) : n • v ∈ Cartan G x ↔ v ∈ Cartan G x :=
  ⟨fun h => by simpa using smul_mem_cartan_of_mem_normalizer hx (inv_mem hn) h,
    smul_mem_cartan_of_mem_normalizer hx hn⟩

/-- The normalizer of the torus preserves the generic points of the Cartan. -/
theorem generic_smul {x : Space G} (hx : Regular G x)
    {n : rationalPoints G} (hn : n ∈ Subgroup.normalizer (torus G x : Set (rationalPoints G)))
    {z : Cartan G x} (hz : z ∈ generic x) :
    Cartan G (n • z.val) = Cartan G x := by
  ext v
  rw [WeylCartanFacts.mem_cartan_smul, show Cartan G z.val = Cartan G x from hz,
    smul_mem_cartan_iff_of_mem_normalizer hx (inv_mem hn)]

/-- An element carrying the Cartan of a regular point `x` onto the Cartan of a regular point
`y` conjugates the torus of `x` onto the torus of `y`. -/
theorem sendsTorus_of_cartan {x y : Space G} (hx : Regular G x) (hy : Regular G y)
    {k : rationalPoints G} (h : ∀ v, v ∈ Cartan G y ↔ k⁻¹ • v ∈ Cartan G x) :
    SendsTorus G x y k := by
  intro t
  rw [WeylCartanFacts.mem_torus_iff hx, WeylCartanFacts.mem_torus_iff hy]
  constructor
  · intro ht w hw
    rw [mul_smul, mul_smul, ht _ ((h w).mp hw), smul_inv_smul]
  · intro ht v hv
    have hw : k • v ∈ Cartan G y := (h _).mpr (by rwa [inv_smul_smul])
    have h1 := ht _ hw
    rw [mul_smul, mul_smul, inv_smul_smul] at h1
    exact (smul_left_cancel_iff k).mp h1

/-- The map from `T \ N(T)` to a fibre of the orbit map over the generic points:
the coset of `n` goes to `(n • Z₀, T n g₀)`. -/
def fibreMap {x : Space G} (hx : Regular G x) {z₀ : Cartan G x} (hz₀ : z₀ ∈ generic x)
    (g₀ : rationalPoints G) :
    LeftQuotient ((torus G x).subgroupOf
        (Subgroup.normalizer (torus G x : Set (rationalPoints G)))) →
      {p // p ∈ generic x ×ˢ Set.univ ∧ orb hx p = orb hx (z₀, Quotient.mk _ g₀)} :=
  descend _ (fun n => ⟨(⟨n.val • z₀.val, smul_mem_cartan_of_mem_normalizer hx n.property
      z₀.property⟩, Quotient.mk _ (n.val * g₀)), ⟨generic_smul hx n.property hz₀, Set.mem_univ _⟩,
      by rw [orb_mk, orb_mk, mul_inv_rev, mul_smul, inv_smul_smul]⟩)
    (fun t n => by
      have ht : (t.val : rationalPoints G) ∈ torus G x := Subgroup.mem_subgroupOf.mp t.property
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change ((t.val : rationalPoints G) * n.val) • z₀.val = n.val • z₀.val
        rw [mul_smul, WeylCartanFacts.smul_eq_of_mem_cartan hx ht
          (smul_mem_cartan_of_mem_normalizer hx n.property z₀.property)]
      · change Quotient.mk _ (((t.val : rationalPoints G) * n.val) * g₀) =
          Quotient.mk _ (n.val * g₀)
        apply Quotient.sound
        exact QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using (torus G x).inv_mem ht))

/-- Over every point of the image of the generic points, the orbit map has exactly
`weylOrder G x` preimages among the generic points. -/
theorem card_fibre {x : Space G} (hx : Regular G x) {y : Space G}
    (hy : y ∈ orb hx '' (generic x ×ˢ Set.univ)) :
    Nat.card {p // p ∈ generic x ×ˢ Set.univ ∧ orb hx p = y} = weylOrder G x := by
  obtain ⟨⟨z₀, q₀⟩, ⟨hz₀, -⟩, rfl⟩ := hy
  induction q₀ using Quotient.inductionOn with
  | h g₀ =>
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fibreMap hx hz₀ g₀) ⟨?_, ?_⟩
  · intro a b hab
    induction a using Quotient.inductionOn with
    | h n =>
    induction b using Quotient.inductionOn with
    | h n' =>
    have h2 := congrArg (fun p => p.val.2) hab
    change Quotient.mk _ (n.val * g₀) = Quotient.mk _ (n'.val * g₀) at h2
    have h3 := QuotientGroup.rightRel_apply.mp (Quotient.exact h2)
    apply Quotient.sound
    refine QuotientGroup.rightRel_apply.mpr (Subgroup.mem_subgroupOf.mpr ?_)
    simpa [mul_assoc] using h3
  · rintro ⟨⟨z, q⟩, ⟨hz, -⟩, hzq⟩
    induction q using Quotient.inductionOn with
    | h g =>
    rw [orb_mk, orb_mk] at hzq
    have hzn : z.val = (g * g₀⁻¹) • z₀.val := by rw [mul_smul, ← hzq, smul_inv_smul]
    have hn : g * g₀⁻¹ ∈ Subgroup.normalizer (torus G x : Set (rationalPoints G)) :=
      Subgroup.mem_set_normalizer_iff.mpr (sendsTorus_of_cartan hx hx fun v => by
        calc v ∈ Cartan G x ↔ v ∈ Cartan G z.val := by rw [show Cartan G z.val = Cartan G x from hz]
          _ ↔ (g * g₀⁻¹)⁻¹ • v ∈ Cartan G z₀.val := by rw [hzn, WeylCartanFacts.mem_cartan_smul]
          _ ↔ (g * g₀⁻¹)⁻¹ • v ∈ Cartan G x := by
            rw [show Cartan G z₀.val = Cartan G x from hz₀])
    refine ⟨Quotient.mk _ ⟨g * g₀⁻¹, hn⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact hzn.symm
    · change Quotient.mk _ (g * g₀⁻¹ * g₀) = Quotient.mk _ g
      rw [inv_mul_cancel_right]

/-- The images of the generic points of two different Cartans of a transversal are
disjoint. -/
theorem disjoint_image (C : Cartans G) {i j : Fin C.n} (hij : i ≠ j) :
    Disjoint (orb (C.regular i) '' (generic (C.point i) ×ˢ Set.univ))
      (orb (C.regular j) '' (generic (C.point j) ×ˢ Set.univ)) := by
  rw [Set.disjoint_left]
  rintro y ⟨⟨z, q⟩, ⟨hz, -⟩, rfl⟩ ⟨⟨z', q'⟩, ⟨hz', -⟩, hzz⟩
  induction q using Quotient.inductionOn with
  | h g =>
  induction q' using Quotient.inductionOn with
  | h g' =>
  rw [orb_mk, orb_mk] at hzz
  have hz'v : z'.val = (g' * g⁻¹) • z.val := by rw [mul_smul, ← hzz, smul_inv_smul]
  refine hij (C.unique i j (g' * g⁻¹) (sendsTorus_of_cartan (C.regular i) (C.regular j)
    fun v => ?_))
  calc v ∈ Cartan G (C.point j) ↔ v ∈ Cartan G z'.val := by
        rw [show Cartan G z'.val = Cartan G (C.point j) from hz']
    _ ↔ (g' * g⁻¹)⁻¹ • v ∈ Cartan G z.val := by rw [hz'v, WeylCartanFacts.mem_cartan_smul]
    _ ↔ (g' * g⁻¹)⁻¹ • v ∈ Cartan G (C.point i) := by
        rw [show Cartan G z.val = Cartan G (C.point i) from hz]

/-- Every regular point is the image of a generic point of some Cartan of a transversal. -/
theorem exists_mem_image (C : Cartans G) {y : Space G} (hy : Regular G y) :
    ∃ i, y ∈ orb (C.regular i) '' (generic (C.point i) ×ˢ Set.univ) := by
  obtain ⟨i, g, hS⟩ := C.covers y hy
  have h1 : torus G (C.point i) ≤ torus G (g⁻¹ • y) := fun t ht => by
    rw [WeylCartanFacts.mem_torus_smul, inv_inv]
    exact (hS t).mp ht
  have h2 : torus G y ≤ torus G (g • C.point i) := fun t ht => by
    rw [WeylCartanFacts.mem_torus_smul]
    apply (hS _).mpr
    simpa [mul_assoc] using ht
  have hc : Cartan G (g⁻¹ • y) = Cartan G (C.point i) := by
    apply le_antisymm
    · intro v hv
      rw [WeylCartanFacts.mem_cartan_smul, inv_inv] at hv
      have h3 := OrbitMeasuresProof.cartan_le hy h2 hv
      rw [WeylCartanFacts.mem_cartan_smul] at h3
      simpa using h3
    · exact OrbitMeasuresProof.cartan_le (C.regular i) h1
  have hmem : g⁻¹ • y ∈ Cartan G (C.point i) := by
    rw [← hc]
    exact OrbitMeasuresProof.mem_cartan.mpr (lie_self _)
  refine ⟨i, ⟨⟨g⁻¹ • y, hmem⟩, Quotient.mk _ g⁻¹⟩, ⟨hc, Set.mem_univ _⟩, ?_⟩
  rw [orb_mk, inv_inv, smul_inv_smul]

end Langlands.Endoscopy.LieKernel.WeylFibres
