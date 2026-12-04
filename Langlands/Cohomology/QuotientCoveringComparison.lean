import Langlands.Sheaf.Equivariant.QuotientCoveringCoefficients
import Langlands.Cohomology.EquivariantDerivedComparison
import Langlands.Cohomology.GroupCohomologyDerivedComparison
import Langlands.Cohomology.GaloisCoveringCech
import Langlands.Cohomology.GaloisCartan
import Langlands.Cohomology.ContractibleAcyclicity

/-! # Cohomology of local coefficients on a quotient covering -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Langlands.Cohomology Langlands.Sheaf.Equivariant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Sheaf.Equivariant.QuotientCovering

open TopCat.LocalHomeomorphOver EquivariantDerivedSections EquivariantDerivedComparison
open TopologicalDerivedSections
open Langlands.Sheaf.CompactSupport (globalSections)

variable {X Y : TopCat.{0}} {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
  {p : X ⟶ Y} (hp : IsQuotientCoveringMap p G)
  {R : Type} [CommRing R]

local notation "Mod" => ModuleCat.{0} R

omit [MulAction G X] [ContinuousConstSMul G X] in
private theorem hasSheafify_aux : HasSheafify (topology Y) (ModuleCat.{0} R) :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (Opens.grothendieckTopology Y) (topology Y) (opensInclusion Y)

attribute [local instance] hasSheafify_aux

private def equivariantToSite : TopologicalSheaf G X Mod ≌ Sheaf (topology Y) Mod :=
  (sheafEquivalence G X Mod).trans
    (Functor.IsDenseSubsite.sheafEquiv (transportTopology G X) (topology Y) (siteFunctor hp) Mod)

include hp in
/-- The representation on global sections of an injective equivariant sheaf is acyclic
for positive group cohomology. -/
theorem isZero_groupCohomology_sectionRepresentation_injective
    (F : TopologicalSheaf G X Mod) [Injective F] (i : ℕ) :
    IsZero (groupCohomology ((sectionRepresentation R G X).obj F) (i + 1)) := by
  let e := equivariantToSite (R := R) hp
  let B := e.functor.obj F
  have : Injective B := e.functor.injective_obj_of_injective inferInstance
  let IsoRep := (sectionRepresentation R G X).mapIso (e.unitIso.app F)
  have he : (sectionRepresentation R G X).obj (e.inverse.obj B) = (galoisOverOpen hp ⊤).rep B := rfl
  exact ((galoisOverOpen hp ⊤).isZero_groupCohomology_rep_of_injective R B i).of_iso
    ((groupCohomology.functor R G (i + 1)).mapIso (IsoRep ≪≫ eqToIso he))

/-- Ordinary global sections of the descended sheaf are invariant global sections
of the equivariant sheaf. -/
def globalSectionsDescentIso :
    (sheafEquiv hp R).inverse ⋙ globalSections (X := Y) (R := R) ≅
      invariantGlobalSections R G X :=
  Functor.isoWhiskerRight (descentPresheafIso hp R) ((CategoryTheory.evaluation _ _).obj (op ⊤))

private def descentCohomologyIso (i : ℕ) :
    (sheafEquiv hp R).inverse ⋙ ordinaryCohomology Y R i ≅ invariantGlobalDerived R G X i := by
  let E := (sheafEquiv hp R).inverse
  let Γ := globalSections (X := Y) (R := R)
  letI : E.Additive := Functor.additive_of_preserves_binary_products E
  letI : E.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels E
  exact (DerivedComparison.rightDerivedCompIso (E ⋙ Γ) (𝟭 Mod) E Γ (Iso.refl _) i).symm ≪≫
    GaloisCartan.GaloisCechSystem.rightDerivedIsoOfIso (globalSectionsDescentIso (R := R) hp) i

/-- For an equivariant sheaf acyclic for ordinary sections of the cover, cohomology
on the quotient is the group cohomology of its global section representation. -/
def cohomologyDescentIso (F : TopologicalSheaf G X Mod)
    (hF : ∀ i, IsZero ((ordinaryCohomology X R (i + 1)).obj ((toSheaf G X Mod).obj F)))
    (i : ℕ) : (ordinaryCohomology Y R i).obj ((sheafEquiv hp R).inverse.obj F) ≅
      groupCohomology ((sectionRepresentation R G X).obj F) i := by
  let T := sectionRepresentation R G X
  let V := forget₂ (Rep.{0} R G) Mod
  have h (n : ℕ) : IsZero (((T ⋙ V).rightDerived (n + 1)).obj F) := by
    let e := DerivedComparison.rightDerivedCompIso T V (𝟭 _) (T ⋙ V) (Iso.refl _) (n + 1)
    exact (hF n).of_iso ((e.symm ≪≫ globalDerivedForgetIso R G X (n + 1)).app F)
  exact (descentCohomologyIso (R := R) hp i).app F ≪≫ groupCohomologyIsoOfSectionAcyclic
    T F h (fun I _ n => isZero_groupCohomology_sectionRepresentation_injective hp I n) i

variable {M : Type} [AddCommGroup M] [Module R M] (ρ : Representation R G M)

local notation "LC" => LocallyConstantSheaf.sheaf (X := X) ρ
local notation "OS" => LocallyConstantDescent.orbitSheaf p ρ (fun δ x => hp.map_smul δ)

private def invariantLocallyConstantSectionsIso (U : Opens Y) :
    ((preimageAction hp).invariantPresheaf R (LC).obj).obj (op U) ≅ (OS).obj.obj (op U) := by
  let e : ((preimageAction hp).invariantPresheaf R (LC).obj).obj (op U) ≃ₗ[R]
      (OS).obj.obj (op U) := by
    refine
      { toFun := fun f => ⟨f.val.toFun, f.val.isLocallyConstant, ?_⟩
        invFun := fun f => ⟨⟨f.val, f.property.1⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    · intro δ x y hy
      let t : LocallyConstant (p ⁻¹' (U : Set Y)) M := f.val
      have he := congrArg (fun s : LocallyConstant _ M => s y) (f.property δ)
      change ρ δ⁻¹⁻¹ (t ⟨δ⁻¹ • y.val, _⟩) = t y at he
      rw [inv_inv] at he
      have hxy : (⟨δ⁻¹ • y.val, (deckAt hp U δ⁻¹).mapsTo _ y.property⟩ :
          p ⁻¹' (U : Set Y)) = x :=
        Subtype.ext (by change δ⁻¹ • y.val = x.val; rw [hy, inv_smul_smul])
      exact he.symm.trans (congrArg (fun z => ρ δ (t z)) hxy)
    · intro δ
      apply LocallyConstant.ext
      intro y
      change ρ δ⁻¹⁻¹ (f.val ⟨δ⁻¹ • y.val, _⟩) = f.val y
      rw [inv_inv]
      exact (f.property.2 δ ⟨δ⁻¹ • y.val, (deckAt hp U δ⁻¹).mapsTo _ y.property⟩ y
        (by simp)).symm
  exact e.toModuleIso

/-- The descended locally constant sheaf is the actual sheaf of equivariant functions
on the inverse image of each open. -/
def locallyConstantDescentIso : (sheafEquiv hp R).inverse.obj LC ≅ OS := by
  let e := (descentPresheafIso (R := R) hp).app LC
  refine (sheafToPresheaf _ _).preimageIso (e ≪≫ NatIso.ofComponents
    (fun U => invariantLocallyConstantSectionsIso hp ρ U.unop) ?_)
  intro U V f
  ext s
  apply Subtype.ext
  funext x
  let t : LocallyConstant ((preimageOpens G p).obj U.unop).openSet M := s.val
  change ρ (1 : G)⁻¹ (t ⟨(1 : G) • x.val, _⟩) = t ⟨x.val, _⟩
  simp

private def constantSectionRepIso [ConnectedSpace X] :
    Rep.of ρ ≅ (sectionRepresentation R G X).obj LC := by
  let D := Langlands.CompactAction.LocallyConstantModule.diagonalRepresentation (X := X) ρ
  let c : M ≃ₗ[R] LocallyConstant X M := LinearEquiv.ofBijective
    (LocallyConstant.constₗ R) ⟨fun _ _ h => congrArg (fun (f : LocallyConstant X M) =>
      f (Classical.arbitrary X)) h, fun f => ⟨f (Classical.arbitrary X),
        LocallyConstant.ext fun x => f.isLocallyConstant.apply_eq_of_preconnectedSpace _ _⟩⟩
  let e : ρ.Equiv D :=
    { toLinearEquiv := c
      isIntertwining' := fun δ => by
        apply LinearMap.ext
        intro m
        apply LocallyConstant.ext
        intro x
        rfl }
  exact Rep.mkIso e ≪≫ LocallyConstantSheaf.globalSectionsRepIso ρ

/-- Cohomology of the descended local coefficients, for a connected cover on which
the constant coefficient sheaf is acyclic. -/
def orbitSheafCohomologyIso [ConnectedSpace X]
    (h : ∀ i, IsZero ((ordinaryCohomology X R (i + 1)).obj ((toSheaf G X Mod).obj LC)))
    (i : ℕ) : (ordinaryCohomology Y R i).obj OS ≅ groupCohomology (Rep.of ρ) i :=
  (ordinaryCohomology Y R i).mapIso (locallyConstantDescentIso hp ρ).symm ≪≫
    cohomologyDescentIso hp LC h i ≪≫
    (groupCohomology.functor R G i).mapIso (constantSectionRepIso ρ).symm

/-- Forgetting the labelled arrows of the moving-space sheaf of locally constant functions
gives the ordinary sheaf of locally constant functions. -/
def locallyConstantUnderlyingIso :
    (toSheaf G X Mod).obj LC ≅ LocallyConstantFunctions.sheaf X R M :=
  (sheafToPresheaf _ _).preimageIso (NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply LocallyConstant.ext
    intro x
    change ρ (1 : G)⁻¹ (LocallyConstant.toFun s ⟨(1 : G) • x.val, _⟩) =
      LocallyConstant.toFun s ⟨x.val, _⟩
    simp))

/-- Cohomology of the descended local coefficients on the quotient of a contractible
space by a covering group action is the group cohomology of the coefficients. -/
def orbitSheafCohomologyIsoOfContractible [ContractibleSpace X] (i : ℕ) :
    (ordinaryCohomology Y R i).obj OS ≅ groupCohomology (Rep.of ρ) i :=
  orbitSheafCohomologyIso hp ρ (fun n =>
    (TopologicalDerivedSections.isZero_ordinaryCohomology_of_contractible (R := R) (M := M)
      n).of_iso ((ordinaryCohomology X R (n + 1)).mapIso (locallyConstantUnderlyingIso ρ))) i

end Langlands.Sheaf.Equivariant.QuotientCovering
