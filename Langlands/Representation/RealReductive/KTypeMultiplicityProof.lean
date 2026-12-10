import Langlands.Representation.RealReductive.KTypeMultiplicityStatement
import Langlands.Representation.KFiniteDual
import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Algebra.SemisimpleHomMultiplicity

/-!
# Multiplicities of compact types: proof

The proof of `KTypeMultiplicityStatement`: on admissible `(𝔤, K)`-modules the multiplicity of
each irreducible compact type is finite, additive on short exact sequences and defined on the
Grothendieck group, and all multiplicities determine the compact restriction.
-/

noncomputable section

open scoped MonoidAlgebra Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.KFiniteDual Langlands.SemisimpleHomMultiplicity Module

namespace KTypeMultiplicity

section Compact

variable {K : Type*} [Group K] [TopologicalSpace K]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A `K`-equivariant linear map as a map of group-algebra modules. -/
def asModuleHom (ρ : Representation ℂ K V) (σ : Representation ℂ K W) (f : V →ₗ[ℂ] W)
    (hf : ∀ k x, f (ρ k x) = σ k (f x)) : ρ.asModule →ₗ[ℂ[K]] σ.asModule :=
  MonoidAlgebra.equivariantOfLinearOfComm
    (σ.asModuleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ ρ.asModuleEquiv.toLinearMap) fun g v => by
      simp
      exact hf g _

/-- Intertwiners from a matrix representation are the maps of group-algebra modules. -/
def gkIntertwinersEquiv (σ : Representation ℂ K W) {d : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    gkIntertwiners σ d τ ≃ₗ[ℂ] ((matrixRep τ).asModule →ₗ[ℂ[K]] σ.asModule) where
  toFun T := asModuleHom (matrixRep τ) σ T T.2
  map_add' S T := by ext; rfl
  map_smul' c T := by ext; rfl
  invFun F := ⟨σ.asModuleEquiv.toLinearMap ∘ₗ F.restrictScalars ℂ ∘ₗ
      (matrixRep τ).asModuleEquiv.symm.toLinearMap, fun k x => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.coe_restrictScalars]
    rw [← matrixRep_apply, Representation.asModuleEquiv_symm_map_rho, F.map_smul,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]⟩
  left_inv T := by ext; rfl
  right_inv F := by ext; rfl

/-- Intertwiners transported along a `K`-equivariant isomorphism. -/
def gkIntertwinersCongr {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    (e : V ≃ₗ[ℂ] W) (he : ∀ k x, e (ρ k x) = σ k (e x)) {d : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    gkIntertwiners ρ d τ ≃ₗ[ℂ] gkIntertwiners σ d τ where
  toFun T := ⟨e.toLinearMap ∘ₗ (T : (Fin d → ℂ) →ₗ[ℂ] V), fun k x => by
    simp [T.2 k x, he]⟩
  map_add' S T := by ext; simp
  map_smul' c T := by ext; simp
  invFun T := ⟨e.symm.toLinearMap ∘ₗ (T : (Fin d → ℂ) →ₗ[ℂ] W), fun k x => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [T.2 k x, LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]⟩
  left_inv T := by ext; simp
  right_inv T := by ext; simp

/-- A simple submodule as a subrepresentation, with the same carrier. -/
def simpleCarrierEquiv {ρ : Representation ℂ K V} (m : Submodule ℂ[K] ρ.asModule) :
    m ≃ₗ[ℂ] (Subrepresentation.ofSubmodule' m).toSubmodule where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [TopologicalSpace K] in
/-- A simple submodule of a representation with finite vectors is finite-dimensional. -/
theorem finiteDimensional_ofSubmodule' {ρ : Representation ℂ K V}
    (hfin : ∀ v : V, FiniteVectors.IsFiniteVector ρ v) (m : Submodule ℂ[K] ρ.asModule)
    [IsSimpleModule ℂ[K] m] :
    FiniteDimensional ℂ (Subrepresentation.ofSubmodule' m).toSubmodule := by
  have : Nontrivial m := IsSimpleModule.nontrivial ℂ[K] m
  obtain ⟨⟨s, hsm⟩, hs0⟩ := exists_ne (0 : m)
  have hs0' : s ≠ 0 := fun h => hs0 (Subtype.ext h)
  have : FiniteDimensional ℂ (FiniteVectors.orbitSpan ρ s) := hfin s
  exact Submodule.finiteDimensional_of_le fun v hv =>
    mem_orbitSpan_of_isSimpleModule m hsm hs0' hv

/-- A finite-dimensional simple submodule is isomorphic to its coordinate matrix
representation. -/
def simpleCoordEquiv {ρ : Representation ℂ K V} (m : Submodule ℂ[K] ρ.asModule)
    [FiniteDimensional ℂ (Subrepresentation.ofSubmodule' m).toSubmodule] :
    m ≃ₗ[ℂ[K]] (matrixRep (subMatrix (Subrepresentation.ofSubmodule' m))).asModule :=
  let T := Subrepresentation.ofSubmodule' m
  let b := Module.finBasis ℂ T.toSubmodule
  let ψ : m ≃ₗ[ℂ] (matrixRep (subMatrix T)).asModule :=
    (simpleCarrierEquiv m).trans (b.equivFun.trans (matrixRep (subMatrix T)).asModuleEquiv.symm)
  { MonoidAlgebra.equivariantOfLinearOfComm ψ.toLinearMap (fun g v => by
      have h1 : simpleCarrierEquiv m (MonoidAlgebra.single g (1 : ℂ) • v) =
          T.toRepresentation g (simpleCarrierEquiv m v) := by
        apply Subtype.ext
        change MonoidAlgebra.single g (1 : ℂ) • (v : ρ.asModule) =
          ρ g (ρ.asModuleEquiv (v : ρ.asModule))
        rw [Representation.single_smul, one_smul]
      have h2 : b.equivFun (T.toRepresentation g (simpleCarrierEquiv m v)) =
          coordRep T g (b.equivFun (simpleCarrierEquiv m v)) := by
        have := equivFun_symm_coordRep T g (b.equivFun (simpleCarrierEquiv m v))
        rw [LinearEquiv.symm_apply_apply] at this
        rw [← this, LinearEquiv.apply_symm_apply]
      change (matrixRep (subMatrix T)).asModuleEquiv.symm
          (b.equivFun (simpleCarrierEquiv m (MonoidAlgebra.single g (1 : ℂ) • v))) =
        MonoidAlgebra.single g (1 : ℂ) • (matrixRep (subMatrix T)).asModuleEquiv.symm
          (b.equivFun (simpleCarrierEquiv m v))
      rw [h1, h2]
      exact Representation.asModuleEquiv_symm_map_rho (matrixRep (subMatrix T)) g _) with
    invFun := ψ.symm
    left_inv := ψ.left_inv
    right_inv := ψ.right_inv }

omit [TopologicalSpace K] in
/-- The coordinate matrix representation of a simple submodule is irreducible. -/
theorem isIrreducible_simpleCoord {ρ : Representation ℂ K V} (m : Submodule ℂ[K] ρ.asModule)
    [IsSimpleModule ℂ[K] m] [FiniteDimensional ℂ (Subrepresentation.ofSubmodule' m).toSubmodule] :
    (matrixRep (subMatrix (Subrepresentation.ofSubmodule' m))).IsIrreducible :=
  (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
    (IsSimpleModule.congr (simpleCoordEquiv m).symm)

/-- Maps from a finite-dimensional simple submodule are the intertwiners from its coordinate
matrix representation. -/
def simpleHomEquiv {ρ : Representation ℂ K V} (σ : Representation ℂ K W)
    (m : Submodule ℂ[K] ρ.asModule)
    [FiniteDimensional ℂ (Subrepresentation.ofSubmodule' m).toSubmodule] :
    (m →ₗ[ℂ[K]] σ.asModule) ≃ₗ[ℂ]
      gkIntertwiners σ _ (subMatrix (Subrepresentation.ofSubmodule' m)) :=
  (homCongrLeft (k := ℂ) m (simpleCoordEquiv m)).trans (gkIntertwinersEquiv σ _).symm

/-- For a simple submodule of an admissible representation, the dimensions of its maps into
two representations with equal multiplicities agree and are finite. -/
theorem simpleHom_finrank (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hfin : ∀ v : V, FiniteVectors.IsFiniteVector ρ v)
    (hcont : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (hadm : IsAdmissibleGKModule ρ)
    (hmult : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      (matrixRep τ).IsIrreducible →
        finrank ℂ (gkIntertwiners ρ d τ) = finrank ℂ (gkIntertwiners σ d τ))
    (m : Submodule ℂ[K] ρ.asModule) [IsSimpleModule ℂ[K] m] :
    FiniteDimensional ℂ (m →ₗ[ℂ[K]] ρ.asModule) ∧
      finrank ℂ (m →ₗ[ℂ[K]] ρ.asModule) = finrank ℂ (m →ₗ[ℂ[K]] σ.asModule) := by
  have := finiteDimensional_ofSubmodule' hfin m
  have hτ := continuous_subMatrix hcont (Subrepresentation.ofSubmodule' m)
  have : FiniteDimensional ℂ (gkIntertwiners ρ _
      (subMatrix (Subrepresentation.ofSubmodule' m))) := hadm _ _ hτ
  refine ⟨LinearEquiv.finiteDimensional (simpleHomEquiv ρ m).symm, ?_⟩
  rw [(simpleHomEquiv ρ m).finrank_eq, (simpleHomEquiv σ m).finrank_eq]
  exact hmult _ _ hτ (isIrreducible_simpleCoord m)

variable [IsTopologicalGroup K] [CompactSpace K]

/-- The isotypic components of an admissible representation are finitely generated over the
group algebra. -/
theorem moduleFinite_isotypicComponent {ρ : Representation ℂ K V}
    (hfin : ∀ v : V, FiniteVectors.IsFiniteVector ρ v)
    (hcont : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (hadm : IsAdmissibleGKModule ρ) (c : Submodule ℂ[K] ρ.asModule)
    (hc : c ∈ isotypicComponents ℂ[K] ρ.asModule) : Module.Finite ℂ[K] c := by
  have := isSemisimpleModule hfin hcont
  have : FiniteDimensional ℂ (Subrepresentation.ofSubmodule' c).toSubmodule :=
    finiteDimensional_block hfin hcont hadm ⟨c, hc⟩
  have : FiniteDimensional ℂ c := LinearEquiv.finiteDimensional (simpleCarrierEquiv c).symm
  exact Module.Finite.of_restrictScalars_finite ℂ ℂ[K] c

/-- Two admissible representations with equal multiplicities of all irreducible types are
equivalent. -/
theorem exists_equiv_of_finrank_eq (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hfinρ : ∀ v : V, FiniteVectors.IsFiniteVector ρ v)
    (hcontρ : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (hadmρ : IsAdmissibleGKModule ρ)
    (hfinσ : ∀ w : W, FiniteVectors.IsFiniteVector σ w)
    (hcontσ : ∀ (w : W) (ℓ : W →ₗ[ℂ] ℂ), Continuous fun k => ℓ (σ k w))
    (hadmσ : IsAdmissibleGKModule σ)
    (hmult : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      (matrixRep τ).IsIrreducible →
        finrank ℂ (gkIntertwiners ρ d τ) = finrank ℂ (gkIntertwiners σ d τ)) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ k x, e (ρ k x) = σ k (e x) := by
  have := isSemisimpleModule hfinρ hcontρ
  have := isSemisimpleModule hfinσ hcontσ
  obtain ⟨eA⟩ := nonempty_linearEquiv (k := ℂ) (A := ℂ[K]) (M := ρ.asModule) (N := σ.asModule)
    (moduleFinite_isotypicComponent hfinρ hcontρ hadmρ)
    (moduleFinite_isotypicComponent hfinσ hcontσ hadmσ)
    (fun m _ => simpleHom_finrank ρ σ hfinρ hcontρ hadmρ hmult m)
    (fun m _ => simpleHom_finrank σ ρ hfinσ hcontσ hadmσ
      (fun d τ h1 h2 => (hmult d τ h1 h2).symm) m)
  refine ⟨ρ.asModuleEquiv.symm.trans ((eA.restrictScalars ℂ).trans σ.asModuleEquiv),
    fun k x => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  rw [Representation.asModuleEquiv_symm_map_rho, eA.map_smul,
    Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]

/-- Multiplicities are additive on short exact sequences with semisimple middle term. -/
theorem finrank_gkIntertwiners_add {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρX : Representation ℂ K U) (ρY : Representation ℂ K V) (ρZ : Representation ℂ K W)
    (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) (hf : ∀ k x, f (ρX k x) = ρY k (f x))
    (hg : ∀ k x, g (ρY k x) = ρZ k (g x)) (hinj : Function.Injective f)
    (hsurj : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (hfinY : ∀ v : V, FiniteVectors.IsFiniteVector ρY v)
    (hcontY : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρY k v))
    (hX : IsAdmissibleGKModule ρX) (hY : IsAdmissibleGKModule ρY)
    (hZ : IsAdmissibleGKModule ρZ) (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ)
    (hτ : Continuous τ) :
    finrank ℂ (gkIntertwiners ρY d τ) =
      finrank ℂ (gkIntertwiners ρX d τ) + finrank ℂ (gkIntertwiners ρZ d τ) := by
  have := isSemisimpleModule hfinY hcontY
  have := hX d τ hτ
  have := hY d τ hτ
  have := hZ d τ hτ
  have := LinearEquiv.finiteDimensional (gkIntertwinersEquiv ρX τ)
  have := LinearEquiv.finiteDimensional (gkIntertwinersEquiv ρY τ)
  have := LinearEquiv.finiteDimensional (gkIntertwinersEquiv ρZ τ)
  rw [(gkIntertwinersEquiv ρX τ).finrank_eq, (gkIntertwinersEquiv ρY τ).finrank_eq,
    (gkIntertwinersEquiv ρZ τ).finrank_eq]
  refine finrank_hom_eq_add (k := ℂ) _ (asModuleHom ρX ρY f hf) (asModuleHom ρY ρZ g hg)
    hinj hsurj ?_
  ext x
  exact SetLike.ext_iff.mp hfg x

end Compact

end KTypeMultiplicity

open KTypeMultiplicity VirtualRepresentation

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Multiplicities of irreducible compact types on admissible `(𝔤, K)`-modules: finiteness,
additivity, the Grothendieck-group homomorphism, and determination of the compact
restriction. -/
theorem kTypeMultiplicity (R : RealReductiveGroup 𝔸 G) :
    KTypeMultiplicityStatement.{u, v, w} R := by
  have : CompactSpace R.maximalCompact :=
    isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  unfold KTypeMultiplicityStatement
  intro IsKType multiplicity
  refine ⟨fun d τ hτ => ?_, fun X Y hX hY hmult => ?_⟩
  · have hadd : ∀ (X Y Z : GKModule.{u, v, w} R) (f : X.Space →ₗ[ℂ] Y.Space)
        (g : Y.Space →ₗ[ℂ] Z.Space), X.IsAdmissible → Y.IsAdmissible → Z.IsAdmissible →
        GKModule.IsShortExact f g →
        multiplicity Y d τ = multiplicity X d τ + multiplicity Z d τ := by
      intro X Y Z f g hX hY hZ hses
      obtain ⟨⟨hfK, -⟩, ⟨hgK, -⟩, hinj, hsurj, hfg⟩ := hses
      have := finrank_gkIntertwiners_add X.compactAction Y.compactAction Z.compactAction f g
        hfK hgK hinj hsurj hfg Y.compatible.1 Y.compatible.2.1 hX hY hZ d τ hτ.1
      change (finrank ℂ _ : ℤ) = (finrank ℂ _ : ℤ) + (finrank ℂ _ : ℤ)
      exact_mod_cast this
    have hiso : ∀ X Y : FiniteLengthHarishChandraModule.{u, v, w} R,
        X.val.IsEquivalent Y.val → multiplicity X.val d τ = multiplicity Y.val d τ := by
      rintro X Y ⟨e, heK, -⟩
      change (finrank ℂ _ : ℤ) = (finrank ℂ _ : ℤ)
      rw [(gkIntertwinersCongr e heK τ).finrank_eq]
    let cls : HarishChandraIsoClass.{u, v, w} R → ℤ :=
      Quotient.lift (fun X => multiplicity X.val d τ) fun X Y h => hiso X Y h
    have hgen : ∀ X : FiniteLengthHarishChandraModule.{u, v, w} R,
        extend cls (generator (harishChandraIsoClass X)) = multiplicity X.val d τ := by
      intro X
      simp only [extend, generator]
      rw [Finsupp.linearCombination_single, one_smul]
      rfl
    have hle : grothendieckRelations.{u, v, w} R ≤ LinearMap.ker (extend cls) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨X, Y, Z, f, g, hses, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hgen]
      rw [hadd X.val Y.val Z.val f g X.2.1 Y.2.1 Z.2.1 hses]
      ring
    refine ⟨fun X hX => hX d τ hτ.1, hadd,
      ((grothendieckRelations.{u, v, w} R).liftQ (extend cls) hle).toAddMonoidHom,
      fun X => ?_⟩
    change (grothendieckRelations.{u, v, w} R).liftQ (extend cls) hle
      ((grothendieckRelations.{u, v, w} R).mkQ (generator (harishChandraIsoClass X))) = _
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hgen]
  · exact exists_equiv_of_finrank_eq X.compactAction Y.compactAction X.compatible.1
      X.compatible.2.1 hX Y.compatible.1 Y.compatible.2.1 hY
      fun d τ h1 h2 => Nat.cast_injective (R := ℤ) (hmult d τ ⟨h1, h2⟩)

end Langlands.RealReductive
