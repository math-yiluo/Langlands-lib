import Langlands.Endoscopy.LieTrace.ImageReduction

/-! # The simultaneous image of regular orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel MeasureTheory Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology
universe u

namespace ImageReduction
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)

/-- Absolute convergence yields linear forms, including the zero extensions. -/
def row (hc : P.Converges) (x : Space G) : Module.Dual ℂ (SchwartzBruhat (Space G)) where
  toFun := P.J x
  map_add' f g := by
    by_cases hx : Regular G x
    · have h : ActionOrbital.orbitFunction (rationalPoints G) x (f + g).val =
          fun q => ActionOrbital.orbitFunction (rationalPoints G) x f.val q +
            ActionOrbital.orbitFunction (rationalPoints G) x g.val q := by
        funext q
        exact Quotient.inductionOn q fun _ => rfl
      simp only [Kernel.J, dite_eq_left hx, ActionOrbital.orbitalIntegral, h,
        integral_add (hc x hx f) (hc x hx g), mul_add]
    · simp [Kernel.J, hx]
  map_smul' c f := by
    by_cases hx : Regular G x
    · have h : ActionOrbital.orbitFunction (rationalPoints G) x (c • f).val =
          fun q => c • ActionOrbital.orbitFunction (rationalPoints G) x f.val q := by
        funext q
        exact Quotient.inductionOn q fun _ => rfl
      simp only [Kernel.J, dite_eq_left hx, ActionOrbital.orbitalIntegral, h, integral_const_mul,
        RingHom.id_apply, smul_eq_mul]
      rw [mul_left_comm]
    · simp [Kernel.J, hx]

theorem surjective (hf : TestFourierStatement.{u}) : Function.Surjective P.hat := by
  intro f
  have h := (hf G ψ P).2.2.1
  refine ⟨P.hat (P.hat (P.hat f)), ?_⟩
  apply Subtype.ext
  funext x
  rw [h, h, neg_neg]

/-- The annihilator of a compact support bound works for every test with that bound. -/
theorem common (hf : TestFourierStatement.{u}) : CommonPeriods P.hat := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have he := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  intro K hK
  refine ⟨he.annihilator K, he.isOpen_annihilator hK, ?_⟩
  intro f hfK t ht x
  rw [(hf G ψ P).2.1, (hf G ψ P).2.1]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : f.val y = 0
  · simp only [hy, mul_zero]
  have hyt := he.mem_annihilator.mp ht y ((SchwartzBruhat.mem_supportedIn.mp hfK) y hy)
  change pairingCharacter ψ P.pairing.form y (x + t) * f.val y =
    pairingCharacter ψ P.pairing.form y x * f.val y
  rw [he.map_add_right, hyt, mul_one]

/-- Local constancy of the ambient density in its integration variable. -/
theorem local_density (hr : RegularStatement.{u}) (hp : P.IsKernel) (N : P.Normalization)
    (x z : Space G) (hz : Regular G z) :
    ∀ᶠ y in 𝓝 z, P.density N x y = P.density N x z := by
  by_cases hx : Regular G x
  · have h := (hr.1 G hp.reductive).2.2 z hz
    have hb := ((hr.2 G hp.reductive ψ P hp.coherent).2 N).2.2 z hz
    have hcont : Continuous (fun y : Space G => (x,y)) := continuous_const.prodMk continuous_id
    have hk := (hcont.tendsto z).eventually (hp.locallyConstant x z hx hz)
    filter_upwards [h.2, hb, hk] with y hy hby hky
    simp only [Kernel.density, hby, hy.2.1, hky]
  · exact Eventually.of_forall fun y => by
      simp only [Kernel.density, hp.zero x y (.inl hx), hp.zero x z (.inl hx), mul_zero]

theorem expansion (hf : TestFourierStatement.{u}) (hr : RegularStatement.{u})
    (hp : P.IsKernel) (N : P.Normalization) (C : Set (Space G)) :
    KernelExpansion P.dx {z | Regular G z} P.hat (fun x : C => row P hp.converges x.val)
      (fun z x => P.density N x.val z) := by
  refine ⟨(hr.1 G hp.reductive).2.1 P.dx (hf G ψ P).1,
    fun z hz x => local_density P hr hp N x.val z hz, ?_⟩
  intro f x
  by_cases hx : Regular G x.val
  · exact hp.represents N x.val hx f
  · have h : ∀ z, P.density N x.val z = 0 := by
      intro z
      rw [Kernel.density, hp.zero x.val z (.inl hx), mul_zero]
    change Integrable _ _ ∧ P.J x.val (P.hat f) = _
    simp [h, Kernel.J, hx]

omit [CharZero F] in
/-- Passing to ambient densities rescales each column by a single nonzero factor. -/
theorem span_density (N : P.Normalization) (C : Set (Space G)) :
    Submodule.span ℂ ((fun z => fun x : C => P.density N x.val z) '' {z | Regular G z}) =
      Submodule.span ℂ ((fun z => fun x : C => P.iHat x.val z) '' {z | Regular G z}) := by
  let a := fun z : Space G => ((N.a / N.b z / lieDiscriminantFactor F z : ℝ) : ℂ)
  have eq : ∀ z, (fun x : C => P.density N x.val z) =
      a z • (fun x : C => P.iHat x.val z) := fun _ => rfl
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z, hz, rfl⟩
    change (fun x : C => P.density N x.val z) ∈ _
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hz, rfl⟩)
  · rintro _ ⟨z, hz, rfl⟩
    change Regular G z at hz
    have hpos : 0 < lieDiscriminantFactor F z := Real.sqrt_pos.mpr (AbsoluteValue.pos _ hz.1)
    have ha : a z ≠ 0 := Complex.ofReal_ne_zero.mpr
      (div_pos (div_pos N.positive (N.toralPositive z hz)) hpos).ne'
    apply (Submodule.smul_mem_iff _ ha).mp
    rw [← eq]
    exact Submodule.subset_span ⟨z, hz, rfl⟩

end ImageReduction
open ImageReduction

theorem imageReduction : ImageReductionStatement.{u} := by
  intro hs hh hf hr F _ _ _ _ _ G _ _ ψ P hp C hC
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have : TotallyDisconnectedSpace F := LocalField.nonarchimedeanLocalFieldTotallyDisconnected F
  have : TotallyDisconnectedSpace (Space G) :=
    (finiteDimensionalCoordinates F (Space G)).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have := (hf G ψ P).1
  obtain ⟨N⟩ := hp.normalization
  let Q := fun x : C => row P hp.converges x.val
  have hq : HoweFinite Q := hh G P hp.reductive hp.converges C hC Q (fun _ _ => rfl)
  have he := hs P.dx {z | Regular G z} P.hat Q (fun z x => P.density N x.val z)
    (surjective P hf) (common P hf) hq (expansion P hf hr hp N C)
  rw [span_density P N C] at he
  exact congrArg (fun p : Submodule ℂ (C → ℂ) => (p : Set (C → ℂ))) he

end Langlands.Endoscopy.LieTrace
