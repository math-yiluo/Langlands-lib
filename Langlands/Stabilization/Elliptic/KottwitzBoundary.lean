import Langlands.Stabilization.Elliptic.KottwitzGroup
import Langlands.Stabilization.Coefficient.Centre
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.Cohomology.Profinite.Cup.Corestriction
import Langlands.Cohomology.Profinite.CrossedHomomorphisms

/-! # The boundary for the regular Kottwitz group and the relative Tamagawa factor -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Galois GaloisCohomology ProfiniteCohomology
open Coefficient Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

variable [NumberField F]

theorem torusAction_open : IsOpen ((torusAction a).ker : Set Γ) := by
  obtain ⟨L, hL, hfix⟩ := torusLatticeGaloisContinuity F K a.torus
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1)
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) L.fixingSubgroup_isOpen
  exact (hfix σ ((IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ)).2

theorem centreAction_open : IsOpen ((centreAction a).ker : Set Γ) := by
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) (torusAction_open a)
  have ht : torusAction a σ = 1 := hσ
  rw [MonoidHom.mem_ker]
  apply LinearMap.ext
  intro x
  obtain ⟨ν, rfl⟩ := (a.corootImage K).mkQ_surjective x
  change a.projection K (torusAction a σ ν) = _
  rw [ht]
  rfl

/-- Inclusion of the dual centre, using additive coordinates. -/
def centreToTorusRep : centreRep (centreAction a) ⟶ centreRep (torusAction a) :=
  Rep.ofHom {
    toLinearMap := LinearMap.lcomp ℤ (Additive ℂˣ) (a.projection K)
    isIntertwining' := fun _ => rfl }

omit [NumberField F] in
private theorem localization_zero {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (φ : P →ₜ* Γ) {A B : Rep.{0} ℤ Γ} [IsSmoothRep A] [IsSmoothRep B]
    (f : A ⟶ B) (x : cohomology A 1)
    (hx : ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : P →* Γ) A)) 1 x = 0) :
    ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : P →* Γ) B)) 1 (coeffMap f 1 x) = 0 := by
  rw [map_coeffMap, Category.comp_id, ← Category.id_comp ((Rep.resFunctor (φ : P →* Γ)).map f),
    ← cohomologyMap_map, hx, map_zero]

abbrev CentreSha := ↥(kerOne (centreAction a) (centreAction_open a))
abbrev TorusSha := ↥(kerOne (torusAction a) (torusAction_open a))

/-- Continuous cohomology of the dual inclusion, restricted to the localization kernels. -/
def centreToTorusSha : CentreSha a →+ TorusSha a :=
  letI := centreRep_smooth (centreAction a) (centreAction_open a)
  letI := centreRep_smooth (torusAction a) (torusAction_open a)
  let c := centreToTorusRep a
  ((coeffMap c 1).hom.toAddMonoidHom.comp
    (kerOne (centreAction a) (centreAction_open a)).subtype).codRestrict _ (by
      intro x
      obtain ⟨hfin, hinf⟩ := (mem_absoluteSha _ _).mp x.property
      apply (mem_absoluteSha _ _).mpr
      exact ⟨fun v => localization_zero (decompositionHom _ ((PlaceEmbeddings.standard F).finite v))
        c x.val (hfin v), fun v hv => localization_zero
          (decompositionHom _ ((PlaceEmbeddings.standard F).infinite v)) c x.val (hinf v hv)⟩)

/-- A geometric lift `t` of `κ` has coboundary representing the given class `c`.
The equation is tested on all cocharacters before projection to the fundamental group. -/
def HasKottwitzBoundary (κ : kottwitzGroup a) (c : CentreSha a) : Prop :=
  letI := centreRep_smooth (centreAction a) (centreAction_open a)
  let A := centreRep (centreAction a)
  ∃ (t : Multiplicative (a.lattice K) →* ℂˣ) (z : cocycles A 1),
    toScDual a t = κ.val.val ∧ (cohomologyπ A 1).hom z = c.val ∧
    ∀ (σ : Γ) (x : a.lattice K),
      let l : a.atChoice K →ₗ[ℤ] Additive ℂˣ := (((cochains A).iCycles 1).hom z).1 (fun _ => σ)
      l (a.projection K x) = Additive.ofMul (t (ofAdd (torusAction a σ⁻¹ x)) / t (ofAdd x))

/-- The remaining exactness assertions and the count in Kottwitz (1986), p. 395. -/
def KottwitzBoundaryStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G), IsEllipticTorus a →
    Finite (CentreSha a) ∧ Finite (TorusSha a) ∧
    (∃ δ : kottwitzGroup a →* Multiplicative (CentreSha a),
      (∀ κ c, (δ κ).toAdd = c ↔ HasKottwitzBoundary a κ c) ∧
      (torusToKottwitz a).range = δ.ker ∧
      ∀ c, centreToTorusSha a c = 0 ↔ ∃ κ, (δ κ).toAdd = c) ∧
    (Nat.card (TorusSha a ⧸ (centreToTorusSha a).range) : ℚ) / Nat.card (kottwitzGroup a) =
      tauOne (centreAction a) (centreAction_open a) / tauOne (torusAction a) (torusAction_open a)

end Langlands.Stabilization.Elliptic
