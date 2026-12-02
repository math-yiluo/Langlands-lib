import Langlands.Correspondence.Laumon.CyclicGaloisCoverLisseTwist
import Langlands.Correspondence.Laumon.LisseLatticeReductionProof
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.GaloisCoverConnected

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme.FiniteEtale
open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace Langlands.Henniart.Laumon

section Cover

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {Q : Type u} [Group Q] [Finite Q] (c : Y.GaloisCover (ULift.{u + 1} Q))
  {s : Spec (.of Ω) ⟶ Y} (x : (fiber s).obj c.toFiniteEtale)

/-- The bijection sending a deck element to its translate of the chosen lift. -/
private def deckFiberEquiv : Q ≃ (fiber s).obj c.toFiniteEtale :=
  Equiv.ofBijective (fun q ↦ (fiber s).map (c.smulHom (ULift.up q)) x)
    ⟨fun _ _ h ↦ congrArg ULift.down (c.eq_of_fiber_map_smulHom_eq s x h), fun z ↦ by
      obtain ⟨g, hg⟩ := c.exists_fiber_map_smulHom s x z
      exact ⟨g.down, hg⟩⟩

/-- Evaluate inverse monodromy at a lift to obtain a homomorphism to the deck group. -/
def cyclicCoverDeckHom : Aut (fiber s) →* Q where
  toFun g := (deckFiberEquiv c x).symm (g⁻¹ • x)
  map_one' := by
    apply (deckFiberEquiv c x).injective
    simp only [inv_one, one_smul, Equiv.apply_symm_apply]
    exact (c.fiber_map_smulHom_one s x).symm
  map_mul' g h := by
    apply (deckFiberEquiv c x).injective
    simp only [Equiv.apply_symm_apply, mul_inv_rev, mul_smul]
    change h⁻¹ • (g⁻¹ • x) = (fiber s).map
      (c.smulHom (ULift.up ((deckFiberEquiv c x).symm (g⁻¹ • x) *
        (deckFiberEquiv c x).symm (h⁻¹ • x)))) x
    rw [show ULift.up (_ * _) = ULift.up ((deckFiberEquiv c x).symm (g⁻¹ • x)) *
      ULift.up ((deckFiberEquiv c x).symm (h⁻¹ • x)) from rfl, c.fiber_map_smulHom_mul]
    rw [show (fiber s).map (c.smulHom (ULift.up ((deckFiberEquiv c x).symm (h⁻¹ • x)))) x =
      h⁻¹ • x from (deckFiberEquiv c x).apply_symm_apply _]
    exact (congrArg (h⁻¹ • ·) ((deckFiberEquiv c x).apply_symm_apply (g⁻¹ • x)).symm).trans
      (mulAction_naturality (fiber s) h⁻¹ (c.smulHom _) x)

/-- The inverse fundamental-group action on the chosen lift is its deck translate. -/
theorem cyclicCoverDeckHom_spec (g : Aut (fiber s)) :
    (fiber s).map (c.smulHom (ULift.up (cyclicCoverDeckHom c x g))) x = g⁻¹ • x :=
  (deckFiberEquiv c x).apply_symm_apply _

/-- The map to the discrete deck group is continuous by continuity of evaluation in a finite
étale fibre. -/
theorem continuous_cyclicCoverDeckHom [TopologicalSpace Q] [DiscreteTopology Q] :
    Continuous (cyclicCoverDeckHom c x) :=
  (continuous_of_discreteTopology (f := (deckFiberEquiv c x).symm)).comp
    (continuous_inv.smul continuous_const)

end Cover

open ProEtale

section Lisse

variable {Y : Scheme.{u}} [ConnectedSpace Y] [IsLocallyNoetherian Y] [CompactSpace Y]
  [IsRegular Y] {Ω : Type u} [Field Ω] {Q : Type u} [Group Q] [Finite Q]
  (c : Y.GaloisCover (ULift.{u + 1} Q))
  {s : Spec (.of (AlgebraicClosure Ω)) ⟶ Y} (x : (fiber s).obj c.toFiniteEtale)
  (ℓ : ℕ) [Fact ℓ.Prime] (θ : Q →* (PadicAlgCl ℓ)ˣ)

/-- The character of a finite étale Galois cover gives a lisse line at the pointed fibre. -/
theorem exists_lisse_coverCharacter :
    ∃ (L : LisseSheaf ℓ Y) (_e : LisseMonodromy.StalkSpace s L ≃ₗ[PadicAlgCl ℓ]
      ULift.{u + 1} (PadicAlgCl ℓ)),
      ∀ (g : Aut (fiber s)) (v : LisseMonodromy.StalkSpace s L),
        (universalLisseMonodromy ℓ Y Ω).rep s L g v =
          ((θ (cyclicCoverDeckHom c x g) : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) • v := by
  let E := PadicAlgCl ℓ
  let V := ULift.{u + 1} E
  let ρ : Representation E Q V := (algebraMap E (Module.End E V)).toMonoidHom.comp
    ((Units.coeHom E).comp θ)
  let _ : TopologicalSpace Q := ⊥
  let _ : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨L, e, he⟩ := (universalLisseMonodromy_isEquivalenceAt ℓ Y Ω s).essSurj V
    (ρ.comp (cyclicCoverDeckHom c x)) (by
      intro φ v
      exact (continuous_of_discreteTopology (f := fun q : Q ↦ φ (ρ q v))).comp
        (continuous_cyclicCoverDeckHom c x))
  refine ⟨L, e, fun g v ↦ e.injective ?_⟩
  rw [he, map_smul]
  rfl

end Lisse

section Generic

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]
  {Q : Type u} [Group Q] [Finite Q] (c : Scheme.GaloisCover (ULift.{u + 1} Q) U)

local notation "K" => C.functionField
local notation "Ω" => SeparableClosure K
local notation "η" => curveGenericPoint C U
local notation "s" => fieldGeometricPoint K Ω ≫ η

/-- Extend a separably closed generic lift to the algebraic closure used by lisse monodromy. -/
def coverGenericLift (x : Spec (.of Ω) ⟶ c.P)
    (hx : x ≫ c.π = Scheme.specAlgebraMap K Ω ≫ η) : (fiber s).obj c.toFiniteEtale :=
  fiberMk s c.toFiniteEtale (Scheme.specAlgebraMap Ω (AlgebraicClosure Ω) ≫ x) <| by
    change (Scheme.specAlgebraMap Ω (AlgebraicClosure Ω) ≫ x) ≫ c.π = s
    rw [Category.assoc, hx]
    exact specMap_comp_specAlgebraMap_comp K Ω η

/-- The homomorphism from inverse fibre action recovers the prescribed generic deck action. -/
theorem cyclicCoverDeckHom_genericPathHom (x : Spec (.of Ω) ⟶ c.P)
    (hx : x ≫ c.π = Scheme.specAlgebraMap K Ω ≫ η) (ψ : Gal(Ω/K) →* Q)
    (hψ : ∀ σ, Spec.map (CommRingCat.ofHom ((σ⁻¹ : Gal(Ω/K)) : Ω →+* Ω)) ≫ x =
      x ≫ c.smul (ULift.up (ψ σ))) (σ : Gal(Ω/K)) :
    cyclicCoverDeckHom c (coverGenericLift U c x hx) (genericPathHom U σ) = ψ σ := by
  apply (deckFiberEquiv c (coverGenericLift U c x hx)).injective
  change (fiber s).map (c.smulHom (ULift.up (cyclicCoverDeckHom c (coverGenericLift U c x hx)
    (genericPathHom U σ)))) (coverGenericLift U c x hx) =
      (fiber s).map (c.smulHom (ULift.up (ψ σ))) (coverGenericLift U c x hx)
  rw [cyclicCoverDeckHom_spec, ← map_inv]
  apply fiber_ext s
  refine (pullbackPathHom_fieldGaloisToAut_smul_left K Ω η σ⁻¹ c.toFiniteEtale
    (coverGenericLift U c x hx)).trans ?_
  rw [fiber_map_left]
  change Spec.map (CommRingCat.ofHom (fieldGaloisLift K Ω σ⁻¹ : AlgebraicClosure Ω →+*
    AlgebraicClosure Ω)) ≫ Scheme.specAlgebraMap Ω (AlgebraicClosure Ω) ≫ x =
      (Scheme.specAlgebraMap Ω (AlgebraicClosure Ω) ≫ x) ≫ c.smul (ULift.up (ψ σ))
  have hcomm : Spec.map (CommRingCat.ofHom (fieldGaloisLift K Ω σ⁻¹ : AlgebraicClosure Ω →+*
      AlgebraicClosure Ω)) ≫ Scheme.specAlgebraMap Ω (AlgebraicClosure Ω) =
      Scheme.specAlgebraMap Ω (AlgebraicClosure Ω) ≫
        Spec.map (CommRingCat.ofHom ((σ⁻¹ : Gal(Ω/K)) : Ω →+* Ω)) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact fieldGaloisLift_algebraMap K Ω σ⁻¹ a
  rw [← Category.assoc, hcomm, Category.assoc, hψ, Category.assoc]

variable [IsLocallyNoetherian U] [CompactSpace (U : Scheme.{u})] [IsRegular U]
  [ConnectedSpace (U : Scheme.{u})] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Scalar monodromy at the geometric generic point gives the prescribed one-entry
matrix in a basis of the generic Galois representation. -/
theorem exists_basis_generic_scalar
    (L : LisseSheaf ℓ U) (e : LisseMonodromy.StalkSpace s L ≃ₗ[PadicAlgCl ℓ]
      ULift.{u + 1} (PadicAlgCl ℓ)) (a : Gal(Ω/K) → PadicAlgCl ℓ)
    (ha : ∀ σ v, (universalLisseMonodromy ℓ U Ω).rep s L (genericPathHom U σ) v = a σ • v) :
    ∃ b : Module.Basis (Fin 1) (PadicAlgCl ℓ) (genericMonodromy C U ℓ L),
      ∀ σ, LinearMap.toMatrix b b ((genericMonodromy C U ℓ L).representation σ) =
        Matrix.of fun _ _ ↦ a σ := by
  let b₀ := (Module.Basis.singleton (Fin 1) (PadicAlgCl ℓ)).map
    (e.trans ULift.moduleEquiv).symm
  refine ⟨b₀.map (LisseMonodromy.upperStarStalkLinearEquiv η (fieldGeometricPoint K Ω) L),
    fun σ ↦ ?_⟩
  refine (toMatrix_genericMonodromy U ℓ L b₀ σ).trans ?_
  ext i j
  rw [Subsingleton.elim j i, LinearMap.toMatrix_apply, ha, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rfl

end Generic

end Langlands.Henniart.Laumon
