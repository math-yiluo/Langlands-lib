import Langlands.Shimura.PEL.HarrisTaylorCMBettiComponentCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMComponentCovering
import Langlands.Sheaf.Equivariant.OrbitSheafBaseChange
import Langlands.Cohomology.QuotientCoveringComparison
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Harris CM Betti cohomology and the cohomology of the component lattices -/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Topology
open NumberField _root_.Algebra Langlands.Cohomology.TopologicalDerivedSections
open scoped TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.Sheaf.Equivariant

section Intertwining

open LocallyConstantDescent

variable {X Y : TopCat.{0}} {R : Type} [CommRing R] {G : Type} [Group G] [MulAction G X]
  (p : X ⟶ Y) (hp : ∀ (g : G) (x : X), p (g • x) = p x)
  {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {ρ : Representation R G M} {ρ' : Representation R G M'}

/-- Composition with an intertwining linear map, on equivariant sections. -/
def orbitSectionsMap (e : M →ₗ[R] M') (he : ∀ g m, ρ' g (e m) = e (ρ g m)) (V : Set Y) :
    orbitSections p ρ V →ₗ[R] orbitSections p ρ' V where
  toFun f := ⟨fun x => e (f.val x), f.property.1.comp e, fun g x y h => by
    change e (f.val y) = ρ' g (e (f.val x))
    rw [f.property.2 g x y h, he]⟩
  map_add' f f' := Subtype.ext (funext fun x => map_add e (f.val x) (f'.val x))
  map_smul' r f := Subtype.ext (funext fun x => map_smul e r (f.val x))

omit [MulAction G X] in
theorem symm_intertwining (e : M ≃ₗ[R] M') (he : ∀ g m, ρ' g (e m) = e (ρ g m)) (g : G)
    (m : M') : ρ g (e.symm m) = e.symm (ρ' g m) := by
  rw [LinearEquiv.eq_symm_apply, ← he, LinearEquiv.apply_symm_apply]

/-- Intertwined representations give isomorphic coefficient sheaves. -/
def orbitSheafIsoOfIntertwining (e : M ≃ₗ[R] M') (he : ∀ g m, ρ' g (e m) = e (ρ g m)) :
    orbitSheaf p ρ hp ≅ orbitSheaf p ρ' hp :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun V =>
    let e' : orbitSections p ρ (V.unop : Set Y) ≃ₗ[R] orbitSections p ρ' (V.unop : Set Y) :=
      { orbitSectionsMap p e.toLinearMap he (V.unop : Set Y) with
        invFun := orbitSectionsMap p e.symm.toLinearMap (symm_intertwining e he)
          (V.unop : Set Y)
        left_inv := fun f => Subtype.ext (funext fun x => e.symm_apply_apply (f.val x))
        right_inv := fun f => Subtype.ext (funext fun x => e.apply_symm_apply (f.val x)) }
    e'.toModuleIso) (by
      intro U V i
      ext f
      rfl))

end Intertwining

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

local notation "X₁" => HarrisUnitaryDomain n (E →+* ℝ) C.distinguished

/-- On one component, the complex scalar extension of the cohomology of the descended
coefficient sheaf is the group cohomology of the component lattice with coefficients in the
specified complex representation. -/
theorem nonempty_cmHarrisComponent_baseChange [Algebra K ℂ] (S : CMHarrisCompactComponents D C U)
    (a : S.index) (i : ℕ) :
    Nonempty ((ℂ ⊗[K] (ordinaryCohomology (TopCat.of (CMHarrisComponentQuotient D C U
        (S.archimedean a) (S.finiteAdelic a))) K i).obj
        (cmHarrisComponentRationalSheaf D C ρ U (S.archimedean a) (S.finiteAdelic a))) ≃ₗ[ℂ]
      groupCohomology (cmHarrisComponentCoefficient D C ρ U (S.archimedean a)
        (S.finiteAdelic a)) i) := by
  let t := S.archimedean a
  let g := S.finiteAdelic a
  let Δ := cmHarrisComponentLattice D C U t g
  let p := cmHarrisOrbitProjection D C U t g
  have hcov : IsQuotientCoveringMap p Δ := isQuotientCoveringMap_cmHarrisComponent D C U S a
  have hp : ∀ (δ : Δ) (x : TopCat.of X₁), p (δ • x) = p x := fun δ _ => hcov.map_smul δ
  have : ContinuousConstSMul Δ X₁ := hcov.toContinuousConstSMul
  have : ContractibleSpace (TopCat.of X₁) := S.contractible
  obtain ⟨hc, ht⟩ := cmHarrisComponentQuotient_compact_t2 D C U S a
  have : CompactSpace (TopCat.of (CMHarrisComponentQuotient D C U t g)) := hc
  have : T2Space (TopCat.of (CMHarrisComponentQuotient D C U t g)) := ht
  have hopen : IsOpenMap p := isOpenMap_quotient_mk'_mul (Γ := Δ) (T := X₁)
  have hsurj : Function.Surjective p := fun y => by
    obtain ⟨x, hx⟩ := Quotient.mk''_surjective (show CMHarrisComponentQuotient D C U t g from y)
    exact ⟨x, hx⟩
  have horb : ∀ x y : X₁, p x = p y → ∃ δ : Δ, y = δ • x := by
    intro x y h
    have h' : (Quotient.mk'' y : CMHarrisComponentQuotient D C U t g) = Quotient.mk'' x :=
      h.symm
    obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.mp (Quotient.eq''.mp h')
    exact ⟨δ, hδ.symm⟩
  let ρK := cmHarrisComponentRationalRep D C ρ U t g
  let ρC : Representation ℂ Δ (ℂ ⊗[K] W) := (cmHarrisUnitaryCoefficientRep D C ρ).comp Δ.subtype
  obtain ⟨e₁⟩ := OrbitSheafBaseChange.nonempty_orbitSheaf_baseChange (L := ℂ) hp ρK hopen hsurj
    horb i
  let c := cmHarrisComponentCoefficientConjugation D C ρ t
  have he : ∀ (δ : Δ) (m : ℂ ⊗[K] W),
      ρC δ (c m) = c (OrbitSheafBaseChange.baseChangeRep (L := ℂ) ρK δ m) := by
    intro δ m
    induction m using TensorProduct.inductionOn with
    | tmul z w => exact cmHarrisComponentCoefficientConjugation_tmul D C ρ U t g δ z w
    | add m₁ m₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  let e₂ := ((ordinaryCohomology (TopCat.of (CMHarrisComponentQuotient D C U t g)) ℂ i).mapIso
    (orbitSheafIsoOfIntertwining p hp c he)).toLinearEquiv
  let e₃ := (QuotientCovering.orbitSheafCohomologyIsoOfContractible hcov ρC i).toLinearEquiv
  exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ e₃⟩

/-- **Betti and lattice cohomology.** The complex scalar extension of the Harris CM Betti
cohomology is the product, over the supplied components, of the group cohomology of the
component lattices with coefficients in the specified complex representations. -/
theorem cmHarrisBettiGroupCohomology : CMHarrisBettiGroupCohomologyStatement D C ρ U := by
  intro _ _ S i
  let : Fintype S.index := @Fintype.ofFinite _ S.finite_index
  let E₀ := (cmHarrisBettiComponentCohomologyIso D C ρ U S i).toLinearEquiv
  exact ⟨LinearEquiv.baseChange K ℂ _ _ E₀ ≪≫ₗ TensorProduct.piRight K ℂ ℂ _ ≪≫ₗ
    LinearEquiv.piCongrRight fun a => (nonempty_cmHarrisComponent_baseChange D C ρ U S a i).some⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
