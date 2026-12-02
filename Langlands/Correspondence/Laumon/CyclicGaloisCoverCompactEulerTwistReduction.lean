import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionCyclicGaloisCoverSteps
import Langlands.Correspondence.Laumon.CyclicGaloisCoverLisseTwist
import Langlands.Correspondence.Laumon.LisseLatticeReductionProof
import Langlands.Correspondence.Laumon.TorsionEulerPoincareFormulaReduction
import Langlands.Correspondence.Laumon.TorsionCompactEulerAdditivity
import Langlands.Correspondence.Laumon.GaloisCoverEquivariantSheaf
import Langlands.Correspondence.Laumon.TorsionCompactRestrictScalars
import Langlands.Correspondence.Laumon.CyclotomicResidueLift
import Langlands.Representation.Finite.CyclicTwistAdditive
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.GaloisCoverConnected

/-!
# Twist invariance of `χ_c` for cyclic covers, from lattice reductions

Let `X` be a proper smooth integral curve over a finite field `k`, `U ⊆ X` a nonempty open, `Λ`
a finite field of characteristic `ℓ ≠ char k`, and `c` a finite étale Galois cover of `U` with
cyclic group `Q` of order prime to `ℓ` and connected total space. For a representation `N` of
`Q`, write `F_N` for the sheaf attached to `N` by `c` (`Scheme.GaloisCover.associatedModuleFunctorOver`).
`CyclicGaloisCoverCompactEulerTwistStatement` (module
`Langlands.Correspondence.Laumon.TorsionCyclicGaloisCoverSteps`) says that for an automorphism
`α` of `Q` and a finite-dimensional representation `M` of `Q` over `Λ`,
`χ_c(U_k̄, F_{M ∘ α}) = χ_c(U_k̄, F_M)`.

This module proves that this statement follows from two statements about `ℓ`-adic sheaves
(`cyclicGaloisCoverCompactEulerTwistReduction`, a proof of
`CyclicGaloisCoverCompactEulerTwistReductionStatement`):

* `LatticeReductionEulerCharacteristicStatement` (module
  `Langlands.Correspondence.Laumon.LisseTorsionModelInputs`): a finite locally constant sheaf
  that is a lattice reduction of a lisse `ℓ`-adic sheaf `F` has the compactly supported Euler
  characteristic of `F`;
* `CyclicGaloisCoverLisseTwistStatement` (module
  `Langlands.Correspondence.Laumon.CyclicGaloisCoverLisseTwist`): for a character `θ` of `Q`
  with values in `ℚ̄_ℓ^×`, there are rank-one lisse sheaves with generic monodromy `θ ∘ ψ` and
  `θ ∘ α ∘ ψ`, where `ψ` is the monodromy of `c`, with the same compactly supported Euler
  characteristic.

The function `M ↦ χ_c(F_{M ∘ α}) - χ_c(F_M)` is additive on short exact sequences. After
extending scalars to a finite extension `L` of `Λ` containing the `|Q|`-th roots of unity, it
suffices to show that it vanishes on the restriction of scalars of the line of a character
`χ : Q → L^×`. Such a character lifts to a character `a` with values in the units of the ring of
integers of a finite extension of `ℚ_ℓ` (module
`Langlands.Correspondence.Laumon.CyclotomicResidueLift`); the sheaf of the line of `χ` is a
lattice reduction of a rank-one lisse sheaf with generic monodromy `a ∘ ψ`, and the sheaf of the
line of `χ ∘ α` is one of a lisse sheaf with monodromy `a ∘ α ∘ ψ`. This is the passage from
`ℓ`-adic to finite coefficients by reduction of lattices that Raynaud makes in the proof of his
Lemme 2 (Raynaud 1965, §4, remark (a), p. 135, and the reduction of formula (4) modulo `ℓ`,
p. 136).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits AlgebraicGeometry
open Langlands.FiniteRep.CyclicTwist
open Langlands.FiniteRep.ModularArtin (IsAdditive)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section RestrictScalars

variable {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V) (Λ L : Type (u + 1)) [Field Λ] [Field L]
  [Algebra Λ L]

/-- The equivariant sections with values in the restriction of scalars `restrictRep Λ W` of a
representation `W` over `L` are the equivariant sections with values in `W`, with scalars
restricted from `L` to `Λ`. -/
def equivariantSectionsRestrictScalarsEquiv (W : Rep.{u + 1} L P) (W' : V.Etale) :
    c.equivariantSectionsOver Λ (restrictRep Λ W) W' ≃ₗ[Λ]
      (ModuleCat.restrictScalars (algebraMap Λ L)).obj
        (ModuleCat.of L (c.equivariantSectionsOver L W W')) where
  toFun s := (⟨s.val, s.property⟩ : c.equivariantSectionsOver L W W')
  invFun s := ⟨s.val, s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The presheaf of equivariant sections with values in `restrictRep Λ W` is the presheaf of
equivariant sections with values in `W`, with scalars restricted from `L` to `Λ`. -/
def equivariantModulePresheafRestrictScalarsIso (W : Rep.{u + 1} L P) :
    c.equivariantModulePresheafOver Λ (restrictRep Λ W) ≅
      c.equivariantModulePresheafOver L W ⋙ ModuleCat.restrictScalars (algebraMap Λ L) :=
  NatIso.ofComponents
    (fun W' ↦ (equivariantSectionsRestrictScalarsEquiv c Λ L W W'.unop).toModuleIso)
    (fun _ ↦ rfl)

/-- **The sheaf attached to a restriction of scalars.** The sheaf of `Λ`-modules attached by `c`
to the restriction of scalars `restrictRep Λ W` of a representation `W` over `L` is the
restriction of scalars of the sheaf of `L`-modules attached to `W`. -/
def associatedModuleRestrictScalarsIso (W : Rep.{u + 1} L P) :
    (c.associatedModuleFunctorOver Λ).obj (restrictRep Λ W) ≅
      (Sheaf.restrictScalars V.smallEtaleTopology (algebraMap Λ L)).obj
        ((c.associatedModuleFunctorOver L).obj W) :=
  (c.associatedModuleFunctorOverObjIso Λ (restrictRep Λ W)).symm ≪≫
    (fullyFaithfulSheafToPresheaf V.smallEtaleTopology (ModuleCat.{u + 1} Λ)).preimageIso
      (X := c.equivariantModuleSheafOver Λ (restrictRep Λ W))
      (Y := (Sheaf.restrictScalars V.smallEtaleTopology (algebraMap Λ L)).obj
        (c.equivariantModuleSheafOver L W))
      (equivariantModulePresheafRestrictScalarsIso c Λ L W) ≪≫
    (Sheaf.restrictScalars V.smallEtaleTopology (algebraMap Λ L)).mapIso
      (c.associatedModuleFunctorOverObjIso L W)

/-- `χ_c` of the sheaf attached to `restrictRep Λ W` is `[L : Λ]` times `χ_c` of the sheaf of
`L`-modules attached to `W`. -/
theorem torsionCompactEulerCharacteristic_associatedModule_restrictRep [Finite Λ] {k : Type u}
    [Field k] (f : V ⟶ Spec (.of k)) [HasCompactification f] (W : Rep.{u + 1} L P) :
    torsionCompactEulerCharacteristic Λ f ((c.associatedModuleFunctorOver Λ).obj (restrictRep Λ W)) =
      Module.finrank Λ L *
        torsionCompactEulerCharacteristic L f ((c.associatedModuleFunctorOver L).obj W) := by
  rw [torsionCompactEulerCharacteristic_congr Λ f (associatedModuleRestrictScalarsIso c Λ L W),
    torsionCompactEulerCharacteristic_restrictScalars]

end RestrictScalars

section Additivity

variable {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V) (Λ : Type (u + 1)) [Field Λ] [Finite Λ]

set_option synthInstance.maxHeartbeats 400000 in
/-- `χ_c` of the sheaves attached by a Galois cover is additive on short exact sequences of
finite-dimensional representations. -/
theorem torsionCompactEulerCharacteristic_associatedModule_add {k : Type u} [Field k]
    (f : V ⟶ Spec (.of k)) [HasCompactification f] [LocallyOfFiniteType f]
    (hΛ : ringChar Λ ≠ ringChar k) (S : ShortComplex (Rep.{u + 1} Λ P)) (hS : S.ShortExact)
    (h₂ : FiniteDimensional Λ S.X₂.V) :
    torsionCompactEulerCharacteristic Λ f ((c.associatedModuleFunctorOver Λ).obj S.X₂) =
      torsionCompactEulerCharacteristic Λ f ((c.associatedModuleFunctorOver Λ).obj S.X₁) +
        torsionCompactEulerCharacteristic Λ f ((c.associatedModuleFunctorOver Λ).obj S.X₃) := by
  have : Finite S.X₂.V := Module.finite_of_finite Λ
  have : Finite S.X₁.V :=
    Finite.of_injective _ ((Rep.mono_iff_injective S.f).1 hS.mono_f)
  have : Finite S.X₃.V :=
    Finite.of_surjective _ ((Rep.epi_iff_surjective S.g).1 hS.epi_g)
  obtain ⟨hl, hr⟩ := galoisCover_associatedModule_exact Λ c
  have hS' := hS.map_of_exact (c.associatedModuleFunctorOver Λ)
  have : Scheme.IsConstructibleSheaf (S.map (c.associatedModuleFunctorOver Λ)).X₁ :=
    Scheme.IsFiniteLocallyConstantSheaf.isConstructibleSheaf
      (isFiniteLocallyConstantSheaf_associatedModule Λ c S.X₁)
  have : Scheme.IsConstructibleSheaf (S.map (c.associatedModuleFunctorOver Λ)).X₂ :=
    Scheme.IsFiniteLocallyConstantSheaf.isConstructibleSheaf
      (isFiniteLocallyConstantSheaf_associatedModule Λ c S.X₂)
  have : Scheme.IsConstructibleSheaf (S.map (c.associatedModuleFunctorOver Λ)).X₃ :=
    Scheme.IsFiniteLocallyConstantSheaf.isConstructibleSheaf
      (isFiniteLocallyConstantSheaf_associatedModule Λ c S.X₃)
  have h := torsionCompactEulerCharacteristic_add Λ f hΛ hS'
  simpa only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃] using h

end Additivity

section Monodromy

open Scheme.FiniteEtale

variable {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V)

/-- **The monodromy of a Galois cover at a geometric point.** Let `c` be a finite étale Galois
cover of `V` with group `P`, `η : Spec K ⟶ V` a morphism from the spectrum of a field and `Ω` a
separably closed field extension of `K`. There are a point `x : Spec Ω ⟶ c.P` above
`Spec Ω ⟶ Spec K ⟶ V` and a homomorphism `ψ : Aut_K(Ω) →* P` with
`Spec σ⁻¹ ≫ x = x ≫ c.smul (ψ σ)` for all `σ`. The points of `c.P` above `Spec Ω ⟶ V` form a
`P`-torsor, and `Spec σ⁻¹ ≫ x` is one of them. -/
theorem exists_point_monodromy {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    (η : Spec (.of K) ⟶ V) :
    ∃ (x : Spec (.of Ω) ⟶ c.P) (_ : x ≫ c.π = Scheme.specAlgebraMap K Ω ≫ η)
      (ψ : Gal(Ω/K) →* P), ∀ σ : Gal(Ω/K),
        Spec.map (CommRingCat.ofHom ((σ⁻¹ : Gal(Ω/K)) : Ω →+* Ω)) ≫ x = x ≫ c.smul ⟨ψ σ⟩ := by
  classical
  let s : Spec (.of Ω) ⟶ V := Scheme.specAlgebraMap K Ω ≫ η
  have : Etale c.π := c.etale
  obtain ⟨y, hy⟩ := c.surjective.surj (s default)
  obtain ⟨x, hx, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed c.π s y (by simpa using hy)
  have hσ (σ : Gal(Ω/K)) : (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ x) ≫ c.π = s := by
    rw [Category.assoc, hx, ← Category.assoc]
    congr 1
    exact Over.w (Scheme.galoisOverHom σ)
  have hex (σ : Gal(Ω/K)) : ∃ g : ULift.{u + 1} P,
      Spec.map (CommRingCat.ofHom ((σ⁻¹ : Gal(Ω/K)) : Ω →+* Ω)) ≫ x = x ≫ c.smul g := by
    obtain ⟨g, hg⟩ := c.exists_fiber_map_smulHom s (fiberMk s c.toFiniteEtale x hx)
      (fiberMk s c.toFiniteEtale _ (hσ σ⁻¹))
    exact ⟨g, (congrArg (fun z ↦ z.left) hg).symm⟩
  choose g hg using hex
  have hfree {a b : ULift.{u + 1} P} (h : x ≫ c.smul a = x ≫ c.smul b) : a = b :=
    c.eq_of_fiber_map_smulHom_eq s (fiberMk s c.toFiniteEtale x hx) (fiber_ext s h)
  refine ⟨x, hx, { toFun := fun σ ↦ (g σ).down, map_one' := ?_, map_mul' := ?_ }, fun σ ↦ ?_⟩
  · change (g 1).down = (1 : ULift.{u + 1} P).down
    congr 1
    apply hfree
    rw [← hg, c.one_smul, Category.comp_id, inv_one]
    have h1 : CommRingCat.ofHom (((1 : Gal(Ω/K)) : Ω →+* Ω)) = 𝟙 (CommRingCat.of Ω) := rfl
    rw [h1, Spec.map_id, Category.id_comp]
  · intro σ τ
    change (g (σ * τ)).down = ((g σ) * (g τ)).down
    congr 1
    apply hfree
    rw [← hg, c.mul_smul, ← Category.assoc, ← hg, Category.assoc, ← hg, ← Category.assoc,
      ← Spec.map_comp, mul_inv_rev]
    rfl
  · exact hg σ

end Monodromy

section Core

variable (L : Type (u + 1)) [Field L]

/-- The scalar `1 × 1` matrices, as a homomorphism on units. -/
def scalarMatrixUnits : Lˣ →* (Matrix (Fin 1) (Fin 1) L)ˣ :=
  Units.map (Matrix.scalar (Fin 1) : L →+* Matrix (Fin 1) (Fin 1) L).toMonoidHom

omit [Field L] in
/-- The `1 × 1` matrix of the scalar `t` has its single entry equal to `t`. -/
lemma scalarMatrixUnits_val [Field L] (t : Lˣ) :
    ((scalarMatrixUnits L t : (Matrix (Fin 1) (Fin 1) L)ˣ) : Matrix (Fin 1) (Fin 1) L) =
      Matrix.of fun _ _ ↦ (t : L) := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [scalarMatrixUnits]

/-- The line of a character `χ` is the representation on `L¹` by the scalar matrices `χ g`. -/
def lineRepIsoUnitsMatrixRep {G : Type u} [Group G] (χ : G →* Lˣ) :
    lineRep χ ≅ Rep.of (unitsMatrixRep ((scalarMatrixUnits L).comp χ)) :=
  Rep.mkIso (Representation.Equiv.mk
    ((ULift.moduleEquiv (R := L) (M := L)).trans (LinearEquiv.funUnique (Fin 1) L L).symm)
    fun g ↦ LinearMap.ext fun t ↦ by
      funext i
      change (χ g : L) • t.down = Matrix.mulVec (n := Fin 1) (m := Fin 1)
        (((scalarMatrixUnits L (χ g) : (Matrix (Fin 1) (Fin 1) L)ˣ) : Matrix (Fin 1) (Fin 1) L))
        (fun _ ↦ t.down) i
      rw [scalarMatrixUnits_val, Matrix.mulVec, dotProduct]
      simp)

variable (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
  (U : X.left.Opens) [Nonempty U] [Finite L] (ℓ : ℕ) [Fact ℓ.Prime]
  {Q : Type u} [Group Q] [Finite Q] (c : Scheme.GaloisCover (ULift.{u + 1} Q) U)
  (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E]
  (φ : PadicAlgCl.integers ℓ E →+* L)

omit [Fintype k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] in
include ℓ in
/-- **The sheaf of a character with integral lift is a lattice reduction.** Let
`x : Spec K(X)^sep ⟶ c.P` lie above the geometric generic point of `U` and let
`ψ : Gal(K(X)^sep/K(X)) →* Q` be the monodromy of `c` at `x`. Let `a : Q →* 𝒪_E^×` and let `F`
be a lisse `ℓ`-adic sheaf on `U` whose generic monodromy acts on a basis vector through
`a ∘ ψ`. Then the sheaf of `L`-modules attached by `c` to the scalar matrices of `φ ∘ a` is a
lattice reduction of `F`. -/
theorem isLatticeReduction_unitsMatrixRep
    (x : Spec (.of (SeparableClosure X.left.functionField)) ⟶ c.P)
    (hx : x ≫ c.π = Scheme.specAlgebraMap X.left.functionField
      (SeparableClosure X.left.functionField) ≫ curveGenericPoint X.left U)
    (ψ : Gal(SeparableClosure X.left.functionField/X.left.functionField) →* Q)
    (hψ : ∀ σ, Spec.map (CommRingCat.ofHom
        ((σ⁻¹ : Gal(SeparableClosure X.left.functionField/X.left.functionField)) :
          SeparableClosure X.left.functionField →+* SeparableClosure X.left.functionField)) ≫
        x = x ≫ c.smul (ULift.up (ψ σ)))
    (a : Q →* (PadicAlgCl.integers ℓ E)ˣ) (F : ProEtale.LisseSheaf ℓ U)
    (b : Module.Basis (Fin 1) (PadicAlgCl ℓ) (genericMonodromy X.left U ℓ F))
    (hb : ∀ σ, LinearMap.toMatrix b b ((genericMonodromy X.left U ℓ F).representation σ) =
      Matrix.of fun _ _ ↦ ((((Units.map (IntegralMatrices.integersMap ℓ E).toMonoidHom).comp a)
        (ψ σ) : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) :
    IsLatticeReduction L U ℓ F ((c.associatedModuleFunctorOver L).obj
      (Rep.of (unitsMatrixRep ((scalarMatrixUnits L).comp ((Units.map φ.toMonoidHom).comp a))))) := by
  refine ⟨E, inferInstance, φ, 1, b, torsionGenericBasis U c _ x hx,
    fun σ ↦ Matrix.of fun _ _ ↦ ((a (ψ σ) : (PadicAlgCl.integers ℓ E)ˣ) :
      PadicAlgCl.integers ℓ E), fun σ ↦ ⟨?_, ?_⟩⟩
  · rw [hb σ]
    ext i j
    rfl
  · have hγ : (Scheme.galoisOverHom σ).left ≫ x = x ≫ c.smul ⟨(ψ σ)⁻¹⟩ := by
      have h := hψ σ⁻¹
      rw [inv_inv, map_inv] at h
      exact h
    rw [toMatrix_torsionGenericBasis U c _ x hx σ (ψ σ) hγ]
    change ((scalarMatrixUnits L ((Units.map φ.toMonoidHom) (a (ψ σ))) :
      (Matrix (Fin 1) (Fin 1) L)ˣ) : Matrix (Fin 1) (Fin 1) L) = _
    rw [scalarMatrixUnits_val]
    ext i j
    rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- **Twisting an integral character does not change `χ_c`.** Let `Q` be a finite cyclic group,
`c` a Galois cover of `U` with group `Q` and connected total space, `a : Q →* 𝒪_E^×` a character
with values in the units of the ring of integers of a finite extension `E` of `ℚ_ℓ`, `φ : 𝒪_E → L`
a ring homomorphism to a finite field `L` and `α` an automorphism of `Q`. Then the sheaves of
`L`-modules attached by `c` to the lines of the characters `φ ∘ a ∘ α` and `φ ∘ a` have the same
`χ_c`, provided lattice reductions have the Euler characteristic of their lisse sheaf and the
`ℓ`-adic twist statement holds. -/
theorem torsionCompactEulerCharacteristic_unitsMatrixRep_twist
    (hLat : LatticeReductionEulerCharacteristicStatement.{u})
    (hTw : CyclicGaloisCoverLisseTwistStatement.{u}) [Fact (ringChar k ≠ ℓ)] [IsCyclic Q]
    [ConnectedSpace c.P] (a : Q →* (PadicAlgCl.integers ℓ E)ˣ) (α : Q ≃* Q) :
    torsionCompactEulerCharacteristic L (openOver X U).hom ((c.associatedModuleFunctorOver L).obj
        (Rep.of (unitsMatrixRep
          ((scalarMatrixUnits L).comp ((Units.map φ.toMonoidHom).comp (a.comp α.toMonoidHom)))))) =
      torsionCompactEulerCharacteristic L (openOver X U).hom ((c.associatedModuleFunctorOver L).obj
        (Rep.of (unitsMatrixRep ((scalarMatrixUnits L).comp ((Units.map φ.toMonoidHom).comp a))))) := by
  obtain ⟨x, hx, ψ, hψ⟩ := exists_point_monodromy c (K := X.left.functionField)
    (Ω := SeparableClosure X.left.functionField) (curveGenericPoint X.left U)
  let θ : Q →* (PadicAlgCl ℓ)ˣ :=
    (Units.map (IntegralMatrices.integersMap ℓ E).toMonoidHom).comp a
  obtain ⟨F, F', b, b', hb, hb', hFF'⟩ := hTw k ℓ X U Q c x hx ψ hψ θ α
  have h₁ := hLat k ℓ X U L F _ (isFiniteLocallyConstantSheaf_associatedModule L c _)
    (isLatticeReduction_unitsMatrixRep L k X U ℓ c E φ x hx ψ hψ a F b hb)
  have h₂ := hLat k ℓ X U L F' _ (isFiniteLocallyConstantSheaf_associatedModule L c _)
    (isLatticeReduction_unitsMatrixRep L k X U ℓ c E φ x hx ψ hψ (a.comp α.toMonoidHom) F' b'
      hb')
  rw [h₁, h₂]
  exact hFF'.symm

set_option synthInstance.maxHeartbeats 400000 in
/-- **Twisting a liftable character does not change `χ_c`.** Under the hypotheses of
`torsionCompactEulerCharacteristic_unitsMatrixRep_twist`, let `χ : Q →* L^×` be the reduction
`φ ∘ a` of an integral character `a`. Then the sheaves attached by `c` to the lines of `χ ∘ α`
and of `χ` have the same `χ_c`. -/
theorem torsionCompactEulerCharacteristic_lineRep_twist
    (hLat : LatticeReductionEulerCharacteristicStatement.{u})
    (hTw : CyclicGaloisCoverLisseTwistStatement.{u}) [Fact (ringChar k ≠ ℓ)] [IsCyclic Q]
    [ConnectedSpace c.P] (a : Q →* (PadicAlgCl.integers ℓ E)ˣ) (χ : Q →* Lˣ)
    (ha : ∀ q, φ (a q) = χ q) (α : Q ≃* Q) :
    torsionCompactEulerCharacteristic L (openOver X U).hom
        ((c.associatedModuleFunctorOver L).obj (lineRep (χ.comp α.toMonoidHom))) =
      torsionCompactEulerCharacteristic L (openOver X U).hom
        ((c.associatedModuleFunctorOver L).obj (lineRep χ)) := by
  have hχ : (Units.map φ.toMonoidHom).comp a = χ := MonoidHom.ext fun q ↦ Units.ext (ha q)
  rw [torsionCompactEulerCharacteristic_congr L _
      ((c.associatedModuleFunctorOver L).mapIso (lineRepIsoUnitsMatrixRep L (χ.comp α.toMonoidHom))),
    torsionCompactEulerCharacteristic_congr L _
      ((c.associatedModuleFunctorOver L).mapIso (lineRepIsoUnitsMatrixRep L χ)), ← hχ]
  exact torsionCompactEulerCharacteristic_unitsMatrixRep_twist L k X U ℓ c E φ hLat hTw a α

end Core

section Main

set_option synthInstance.maxHeartbeats 400000 in
/-- **Twist invariance of `χ_c` from lattice reductions and the `ℓ`-adic twist statement.**
`LatticeReductionEulerCharacteristicStatement` and `CyclicGaloisCoverLisseTwistStatement` imply
`CyclicGaloisCoverCompactEulerTwistStatement`. -/
theorem cyclicGaloisCoverCompactEulerTwist_of_lattice
    (hLat : LatticeReductionEulerCharacteristicStatement.{u})
    (hTw : CyclicGaloisCoverLisseTwistStatement.{u}) :
    CyclicGaloisCoverCompactEulerTwistStatement.{u} := by
  intro k _ _ X _ _ _ U _ Λ _ _ hΛ Q _ _ _ c _ hQ α M hM
  classical
  set ℓ := ringChar Λ with hℓ
  have : CharP Λ ℓ := ringChar.charP Λ
  have : Fact ℓ.Prime := ⟨CharP.char_is_prime Λ ℓ⟩
  have : Fact (ringChar k ≠ ℓ) := ⟨Ne.symm hΛ⟩
  have := hM
  let f : Rep.{u + 1} Λ Q → ℝ := fun V ↦
    (torsionCompactEulerCharacteristic Λ (openOver X U).hom
        ((c.associatedModuleFunctorOver Λ).obj ((Rep.resFunctor α.toMonoidHom).obj V)) : ℝ) -
      torsionCompactEulerCharacteristic Λ (openOver X U).hom
        ((c.associatedModuleFunctorOver Λ).obj V)
  have hf : IsAdditive f := by
    intro S hS h₂
    have hS' : (S.map (Rep.resFunctor α.toMonoidHom)).ShortExact :=
      (Rep.shortExact_res α.toMonoidHom).2 hS
    have e₁ := torsionCompactEulerCharacteristic_associatedModule_add c Λ (openOver X U).hom hΛ S
      hS h₂
    have h₂' : FiniteDimensional Λ (S.map (Rep.resFunctor α.toMonoidHom)).X₂.V := h₂
    have e₂ := torsionCompactEulerCharacteristic_associatedModule_add c Λ (openOver X U).hom hΛ
      (S.map (Rep.resFunctor α.toMonoidHom)) hS' h₂'
    simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃] at e₂
    simp only [f]
    rw [e₁, e₂]
    push_cast
    ring
  have hn0 : 0 < Nat.card Q := Nat.card_pos
  obtain ⟨L, hL, E, hE, φ, ω, hω, hφω⟩ :=
    CyclotomicResidueLift.exists_isPrimitiveRoot ℓ (Nat.card Q) hQ hn0 Λ
  have : Finite L := Module.finite_of_finite Λ
  have hsplit : Polynomial.Splits (Polynomial.X ^ Nat.card Q - 1 : Polynomial L) := by
    have h := Polynomial.X_pow_sub_one_splits hφω
    rwa [map_one] at h
  let g : Rep.{u + 1} L Q → ℝ := fun W ↦ f (restrictRep Λ W)
  have hg : IsAdditive g := isAdditive_restrict hf
  have hline (χ : Q →* Lˣ) : g (lineRep χ) = 0 := by
    obtain ⟨a, ha⟩ := CyclotomicResidueLift.exists_lift φ hn0 hω hφω rfl χ
    have h := torsionCompactEulerCharacteristic_lineRep_twist L k X U ℓ c E φ hLat hTw a χ ha α
    change ((torsionCompactEulerCharacteristic Λ (openOver X U).hom
        ((c.associatedModuleFunctorOver Λ).obj
          (restrictRep Λ (lineRep (χ.comp α.toMonoidHom)))) : ℤ) : ℝ) -
      (torsionCompactEulerCharacteristic Λ (openOver X U).hom
        ((c.associatedModuleFunctorOver Λ).obj (restrictRep Λ (lineRep χ))) : ℝ) = 0
    rw [torsionCompactEulerCharacteristic_associatedModule_restrictRep c Λ L,
      torsionCompactEulerCharacteristic_associatedModule_restrictRep c Λ L, h, sub_self]
  have h0 := eq_zero_of_forall_lineRep hsplit hg hline (baseChangeRep L M)
  change f (restrictRep Λ (baseChangeRep L M)) = 0 at h0
  rw [← hf.congr (restrictBaseChangeIso L M), sum_piRep hf, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h0
  have hfM : f M = 0 :=
    (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have hfM' : ((torsionCompactEulerCharacteristic Λ (openOver X U).hom
      ((c.associatedModuleFunctorOver Λ).obj (Rep.res α.toMonoidHom M)) : ℤ) : ℝ) =
      (torsionCompactEulerCharacteristic Λ (openOver X U).hom
        ((c.associatedModuleFunctorOver Λ).obj M) : ℝ) :=
    sub_eq_zero.1 hfM
  exact_mod_cast hfM'

/-- **The twist invariance of `χ_c` reduced to lattice reductions and to `ℓ`-adic sheaves.**
`LatticeReductionEulerCharacteristicStatement` (a finite locally constant lattice reduction of a
lisse `ℓ`-adic sheaf has the same compact-support Euler characteristic) and
`CyclicGaloisCoverLisseTwistStatement` (twist invariance of the compact-support Euler
characteristic for the lisse `ℓ`-adic sheaves of characters of the cover) together imply
`CyclicGaloisCoverCompactEulerTwistStatement`. -/
def CyclicGaloisCoverCompactEulerTwistReductionStatement : Prop :=
  LatticeReductionEulerCharacteristicStatement.{u} → CyclicGaloisCoverLisseTwistStatement.{u} →
    CyclicGaloisCoverCompactEulerTwistStatement.{u}

/-- Proof of `CyclicGaloisCoverCompactEulerTwistReductionStatement`, by
`cyclicGaloisCoverCompactEulerTwist_of_lattice`. -/
theorem cyclicGaloisCoverCompactEulerTwistReduction :
    CyclicGaloisCoverCompactEulerTwistReductionStatement.{u} :=
  cyclicGaloisCoverCompactEulerTwist_of_lattice

end Main

end Langlands.Henniart.Laumon
