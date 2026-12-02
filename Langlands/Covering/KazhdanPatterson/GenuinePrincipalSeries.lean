import Langlands.Covering.KazhdanPatterson.CoveredLeviCoinduction
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Group.GL.SingletonBlocks
import Langlands.Representation.Induction.Definitions
import Langlands.Representation.Whittaker.GeneralLinear

/-! # The genuine principal series of a cover of `GL` and its Whittaker functionals -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape upperUnipotent)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

universe uA uG uF uV

section CharacterInduction

variable {A : Type uA} [CommGroup A] {G : Type uG} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (ι : A →* G) (ε : FaithfulCoefficientCharacter A)
  (hc : ∀ a, ι a ∈ Subgroup.center G) (Ω : Subgroup G) (hΩ : ∀ a, ι a ∈ Ω)
  (ω : Ω →* ℂˣ) (hω : ∀ a, ω ⟨ι a, hΩ a⟩ = ε.val a)

include hc hω in
/-- Smooth induction of a character agreeing with `ε` on central coefficients is genuine. -/
theorem characterInduction_genuine :
    genuineSmoothProperty ι ε
      ((Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))) := by
  intro a f
  obtain ⟨⟨g, hg⟩, hsm⟩ := f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change g (x * ι a) = (ε.val a : ℂ) • g x
  rw [Subgroup.mem_center_iff.mp (hc a) x]
  refine (hg ⟨ι a, hΩ a⟩ x).trans ?_
  rw [← hω a]
  rfl

/-- Smooth induction from `Ω` of a character agreeing with `ε` on the central coefficients. -/
def genuineCharacterInduction : GenuineSmoothRep.{uA, uG, uG} ι ε :=
  ⟨(Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω)),
    characterInduction_genuine ι ε hc Ω hΩ ω hω⟩

end CharacterInduction

attribute [local instance] trivialCoefficientAction

section PrincipalSeries

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ))
  (hΩ : ∀ a, leviCoefficientInclusion σ (BlockShape.singletons r) a ∈ Ω)
  (ω : Ω →* ℂˣ) (hω : ∀ a, ω ⟨_, hΩ a⟩ = ε.val a)

/-- The genuine representation of the torus preimage induced from a character of `Ω`. -/
def genuineTorusInduction :
    KPGenuineLeviSmoothRep.{uF, uF} σ D.topology ε (BlockShape.singletons r) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact genuineCharacterInduction (leviCoefficientInclusion σ (BlockShape.singletons r)) ε
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ) Ω hΩ ω hω

/-- The genuine principal series: normalized induction of the torus representation. -/
def kpGenuinePrincipalSeries : KPGenuineSmoothRep.{uF, uF} σ D.topology ε :=
  (kpNormalizedInduction.{uF, uF} σ D hn ε (BlockShape.singletons r)).obj
    (genuineTorusInduction σ D ε Ω hΩ ω hω)

end PrincipalSeries

section Radical

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The radical of every lifted standard parabolic projects into the upper unipotent group. -/
theorem kpParabolicRadical_projection_mem_upperUnipotent (B : BlockShape r) {x : σ.Extension}
    (hx : x ∈ @ClosedSemidirect.Triple.U σ.Extension _ D.topology (kpParabolicTriple σ D hn B)) :
    projection σ x ∈ upperUnipotent r F := by
  obtain ⟨u, rfl⟩ := hx
  let u' : B.unipotentSubgroup F := u
  have h := (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property u'
  convert B.unipotentSubgroup_le_upperUnipotent u'.property using 1

/-- The radical of the lifted upper triangular parabolic maps onto the upper unipotent group. -/
theorem map_projection_kpParabolicRadical_singletons :
    (@ClosedSemidirect.Triple.U σ.Extension _ D.topology
      (kpParabolicTriple σ D hn (BlockShape.singletons r))).map (projection σ) =
        upperUnipotent r F := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ hx
  · intro g hg
    rw [← BlockShape.singletons_unipotentSubgroup] at hg
    let s := (blockUnipotentSplitting (BlockShape.singletons r) n hn (projection σ)
      (projection_surjective σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
    exact ⟨s.val ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, s.property ⟨g, hg⟩⟩

end Radical

section Whittaker

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (ψ : UnitaryAdditiveCharacter F)

/-- The lifted upper unipotent group: the radical of the lifted upper triangular parabolic. -/
def kpWhittakerSubgroup : Subgroup σ.Extension :=
  @ClosedSemidirect.Triple.U σ.Extension _ D.topology
    (kpParabolicTriple σ D hn (BlockShape.singletons (r + 1)))

/-- The standard generic character, pulled back along the projection of the lifted group. -/
def kpWhittakerCharacter : kpWhittakerSubgroup σ D hn →* ℂˣ :=
  (Whittaker.standardCharacter ψ r).comp
    (((projection σ).comp (kpWhittakerSubgroup σ D hn).subtype).codRestrict
      (upperUnipotent (r + 1) F)
      (fun x => kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ x.property))

/-- The character is `ψ` of the first-superdiagonal sum of the projected matrix. -/
theorem kpWhittakerCharacter_apply (x : kpWhittakerSubgroup σ D hn) :
    (kpWhittakerCharacter σ D hn ψ x : ℂ) =
      ψ.complex (∑ i : Fin r, (projection σ x.val).val i.castSucc i.succ) :=
  rfl

/-- Whittaker functionals: linear forms `ℓ` with `ℓ (ρ x v) = θ x * ℓ v` on the lifted group. -/
def kpWhittakerFunctionals {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V) : Submodule ℂ (Module.Dual ℂ V) :=
  Whittaker.functionals (kpWhittakerSubgroup σ D hn) (kpWhittakerCharacter σ D hn ψ) ρ

theorem mem_kpWhittakerFunctionals {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V) (ℓ : Module.Dual ℂ V) :
    ℓ ∈ kpWhittakerFunctionals σ D hn ψ ρ ↔
      ∀ x : kpWhittakerSubgroup σ D hn, ∀ v, ℓ (ρ x.val v) = (kpWhittakerCharacter σ D hn ψ x : ℂ) * ℓ v :=
  Iff.rfl

end Whittaker

end Langlands.KazhdanPatterson
