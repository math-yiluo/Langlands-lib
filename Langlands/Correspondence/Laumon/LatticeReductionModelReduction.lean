import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LatticeReductionModelInputs
import Langlands.Correspondence.Laumon.GenericPathHomSurjective
import Langlands.AlgebraicGeometry.GaloisCoverStalkAction

/-!
# The lattice-reduction model from the Euler-characteristic comparison

This module proves `LatticeReductionModelReductionStatement` of the module
`Langlands.Correspondence.Laumon.LatticeReductionModelInputs`: the comparison of compact-support
Euler characteristics `MonodromyLatticeEulerCharacteristicStatement`, stated through the
fundamental group, implies `LatticeReductionModelStatement`.

Given the matrices `A σ ∈ M_n(𝒪_E)` of the generic monodromy of a lisse sheaf `F` on `U` and
`φ : 𝒪_E → Λ` to a finite field, the proof builds the finite locally constant sheaf `G` of the
reduced representation of the fundamental group `π₁(U, t̄)` at the geometric generic point,
through a finite Galois cover of `U`, and checks that `F` and `G` satisfy the hypotheses of the
comparison.

## Main results

* `IntegralMatrices.isOpen_ker_residueMatrixHom`: reduction modulo the maximal ideal of
  integral matrices of a continuous representation has open kernel.
* `IntegralMatrices.maximalIdeal_le_ker`: a ring homomorphism from `𝒪_L` to a finite field
  kills the maximal ideal.
* `exists_model_of_genericMatrices`: on a nonempty open `U` of an integral scheme, with `U`
  locally noetherian, quasi-compact, regular and connected, matrices of the generic monodromy
  give matrices of the monodromy at `t̄` and a finite locally constant sheaf `G` whose generic
  Galois module and stalk at `t̄` carry the reduced matrices.
* `latticeReductionModelReduction : LatticeReductionModelReductionStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme.FiniteEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

namespace IntegralMatrices

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The reduction modulo the maximal ideal of integral matrices of a continuous representation
has open kernel: if the matrices of `ρ g` in a basis `b` are the matrices `A g` over `𝒪_L`, and
`g ↦ A g` is multiplicative, then the kernel of `g ↦ A g mod 𝔪_L` is an open subgroup. It
contains the open set of `g` whose matrix entries are at distance `< 1` from those of the
identity. -/
theorem isOpen_ker_residueMatrixHom {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    (ρ : Representation (PadicAlgCl ℓ) G V)
    (hρ : ∀ (φ : Module.Dual (PadicAlgCl ℓ) V) (v : V), Continuous fun g ↦ φ (ρ g v))
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L] {n : ℕ}
    (b : Module.Basis (Fin n) (PadicAlgCl ℓ) V)
    (A : G →* Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ L))
    (hA : ∀ g, LinearMap.toMatrix b b (ρ g) = (A g).map (integersMap ℓ L)) :
    IsOpen ((residueMatrixHom A).ker : Set G) := by
  classical
  have hcont (i j : Fin n) : Continuous fun g ↦ integersMap ℓ L (A g i j) := by
    refine (hρ (b.coord i) (b j)).congr fun g ↦ ?_
    rw [← Matrix.map_apply (f := integersMap ℓ L), ← hA, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
  let S : Set G := ⋂ i, ⋂ j,
    (fun g ↦ integersMap ℓ L (A g i j) -
      integersMap ℓ L ((1 : Matrix (Fin n) (Fin n) _) i j)) ⁻¹' Metric.ball 0 1
  have hS : IsOpen S :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      Metric.isOpen_ball.preimage ((hcont i j).sub continuous_const)
  have h1S : (1 : G) ∈ S := by
    simp only [S, Set.mem_iInter, Set.mem_preimage, map_one, sub_self, Metric.mem_ball,
      dist_self, zero_lt_one, implies_true]
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hS.mem_nhds h1S) fun g hg ↦ ?_)
  simp only [S, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hg
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  apply Units.ext
  rw [coe_residueMatrixHom_apply, Units.val_one]
  ext i j
  have h : A g i j - (1 : Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ L)) i j ∈
      IsLocalRing.maximalIdeal (PadicAlgCl.integers ℓ L) :=
    mem_maximalIdeal_of_norm_lt_one ℓ L _ (by rw [map_sub]; exact hg i j)
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h
  rw [Matrix.map_apply, h, Matrix.one_apply, Matrix.one_apply,
    apply_ite (IsLocalRing.residue (PadicAlgCl.integers ℓ L)), map_one, map_zero]

/-- A ring homomorphism from `𝒪_L` to a finite field kills the maximal ideal: its kernel is a
prime ideal, nonzero as it contains the characteristic of the field, hence maximal in the
principal ideal domain `𝒪_L`. -/
theorem maximalIdeal_le_ker (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] L] {Λ : Type*} [Field Λ] [Finite Λ]
    (φ : PadicAlgCl.integers ℓ L →+* Λ) :
    IsLocalRing.maximalIdeal (PadicAlgCl.integers ℓ L) ≤ RingHom.ker φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hne : RingHom.ker φ ≠ ⊥ := by
    intro h
    have hp : ((ringChar Λ : ℕ) : PadicAlgCl.integers ℓ L) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_natCast, ringChar.Nat.cast_ringChar]
    rw [h, Ideal.mem_bot] at hp
    have h' := congrArg (integersMap ℓ L) hp
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h'
    exact CharP.char_ne_zero_of_finite Λ (ringChar Λ) h'
  exact (IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal hne)).ge

end IntegralMatrices

set_option backward.isDefEq.respectTransparency false

section Model

open IntegralMatrices

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]
  [IsLocallyNoetherian U] [CompactSpace (U : Scheme.{u})] [IsRegular U]
  [ConnectedSpace (U : Scheme.{u})] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "t̄" => fieldGeometricPoint C.functionField (SeparableClosure C.functionField) ≫
  curveGenericPoint C U

/-- **A model of the reduction of a generic lattice.** Let `U` be a nonempty open of an integral
scheme `C`, locally noetherian, quasi-compact, regular and connected, `F` a lisse `ℓ`-adic sheaf
on `U`, `b` a basis of its generic monodromy in which `σ ∈ Gal(K^sep/K)` acts by the matrix
`A σ` over `𝒪_E`, `φ : 𝒪_E → Λ` a ring homomorphism to a finite field and `π` a fundamental
group at the geometric generic point `t̄`. Then there are a basis `bt` of the stalk `F_t̄` and
matrices `A' g` over `𝒪_E` of the monodromy of `g ∈ π` in it, and a finite locally constant
sheaf `G` of `Λ`-modules on `U` with a basis of its generic Galois module in which `σ` acts by
`(A σ).map φ` and a basis of its stalk at `t̄` in which `g ∈ π` acts by `(A' g).map φ`. -/
theorem exists_model_of_genericMatrices (F : ProEtale.LisseSheaf ℓ U)
    (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
    (b : Module.Basis (Fin n) (PadicAlgCl ℓ) (genericMonodromy C U ℓ F))
    (A : Gal(SeparableClosure C.functionField/C.functionField) →
      Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E))
    (hA : ∀ g, LinearMap.toMatrix b b ((genericMonodromy C U ℓ F).representation g) =
      (A g).map (fun a ↦ algebraMap E (PadicAlgCl ℓ) a))
    (Λ : Type (u + 1)) [Field Λ] [Finite Λ] (φ : PadicAlgCl.integers ℓ E →+* Λ)
    (π : Type u) [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
    [∀ P, MulAction π ((fiber t̄).obj P)] [PreGaloisCategory.IsFundamentalGroup (fiber t̄) π] :
    ∃ (bt : Module.Basis (Fin n) (PadicAlgCl ℓ) (ProEtale.LisseMonodromy.StalkSpace t̄ F))
      (A' : π → Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E)),
      (∀ g, LinearMap.toMatrix bt bt ((ProEtale.universalLisseMonodromy ℓ U
          (SeparableClosure C.functionField)).rep t̄ F (PreGaloisCategory.toAut (fiber t̄) π g)) =
        (A' g).map (fun a ↦ algebraMap E (PadicAlgCl ℓ) a)) ∧
      ∃ (G : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
        (hG : Scheme.IsFiniteLocallyConstantSheaf G),
        (∃ b₀ : Module.Basis (Fin n) Λ (torsionGenericMonodromy Λ U G),
          ∀ g, LinearMap.toMatrix b₀ b₀ ((torsionGenericMonodromy Λ U G).ρ g) = (A g).map φ) ∧
        ∃ bG : Module.Basis (Fin n) Λ
            (((Scheme.pointSmallEtale t̄).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj G),
          ∀ g, LinearMap.toMatrix bG bG (hG.galoisRep t̄ π g) = (A' g).map φ := by
  classical
  have hsurj := genericPathHom_surjective U
  let e := ProEtale.LisseMonodromy.upperStarStalkLinearEquiv (curveGenericPoint C U)
    (fieldGeometricPoint C.functionField (SeparableClosure C.functionField)) F
  let bt := b.map e.symm
  have hbt : bt.map e = b := by
    ext i
    rw [Module.Basis.map_apply, Module.Basis.map_apply]
    exact e.apply_symm_apply _
  have hinj : Function.Injective fun M : Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E) ↦
      M.map (integersMap ℓ E) :=
    Matrix.map_injective (integersMap_injective ℓ E)
  let ρ := (ProEtale.universalLisseMonodromy ℓ U (SeparableClosure C.functionField)).rep t̄ F
  have hgen (σ) : LinearMap.toMatrix bt bt (ρ (genericPathHom U σ)) =
      (A σ).map (integersMap ℓ E) := by
    rw [← toMatrix_genericMonodromy U ℓ F bt σ, hbt]
    exact hA σ
  let A₀ : Aut (fiber t̄) → Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E) :=
    fun g ↦ A (Function.surjInv hsurj g)
  have hA₀ (g) : LinearMap.toMatrix bt bt (ρ g) = (A₀ g).map (integersMap ℓ E) := by
    conv_lhs => rw [← Function.surjInv_eq hsurj g]
    exact hgen _
  let A₁ : Aut (fiber t̄) →* Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E) :=
    { toFun := A₀
      map_one' := hinj (by
        change (A₀ 1).map (integersMap ℓ E) = (1 : Matrix (Fin n) (Fin n) _).map _
        rw [← hA₀, map_one, LinearMap.toMatrix_one,
          Matrix.map_one _ (map_zero (integersMap ℓ E)) (map_one (integersMap ℓ E))])
      map_mul' := fun g h ↦ hinj (by
        change (A₀ (g * h)).map (integersMap ℓ E) = (A₀ g * A₀ h).map (integersMap ℓ E)
        rw [← hA₀, Matrix.map_mul, ← hA₀, ← hA₀, map_mul, LinearMap.toMatrix_mul]) }
  have hA₁ (g) : LinearMap.toMatrix bt bt (ρ g) = (A₁ g).map (integersMap ℓ E) := hA₀ g
  have hA₁gen (σ) : A₁ (genericPathHom U σ) = A σ :=
    hinj ((hA₁ _).symm.trans (hgen σ))
  have hM := ProEtale.universalLisseMonodromy_isEquivalenceAt ℓ U
    (SeparableClosure C.functionField) t̄
  have hopen := isOpen_ker_residueMatrixHom ℓ ρ (hM.continuous_rep F) E bt A₁ hA₁
  -- the reduction along `φ`
  let ψ : IsLocalRing.ResidueField (PadicAlgCl.integers ℓ E) →+* Λ :=
    Ideal.Quotient.lift _ φ fun a ha ↦ maximalIdeal_le_ker ℓ E φ ha
  let χ := (Units.map (RingHom.mapMatrix ψ).toMonoidHom).comp (residueMatrixHom A₁)
  have hχ (g) : (χ g : Matrix (Fin n) (Fin n) Λ) = (A₁ g).map φ := by
    ext i j
    rfl
  have hker : (residueMatrixHom A₁).ker ≤ χ.ker := fun g hg ↦ by
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  -- the Galois cover of `U` trivializing the reduction
  obtain ⟨P, _, _, c, ψ', x, hsurjψ, hψker, hx⟩ :=
    exists_galoisCover_of_isOpen t̄ χ.ker (Subgroup.isOpen_mono hker hopen)
  let χ' := ψ'.liftOfRightInverse (Function.surjInv hsurjψ)
    (Function.rightInverse_surjInv hsurjψ) ⟨χ, hψker⟩
  have hχ' (g) : χ' (ψ' g) = χ g :=
    ψ'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hsurjψ) ⟨χ, hψker⟩ g
  obtain ⟨p₀, hp₀, hx₀⟩ := exists_genericLift C.functionField (SeparableClosure C.functionField)
    (curveGenericPoint C U) c x
  let N := Rep.of (unitsMatrixRep χ')
  have hG := c.isFiniteLocallyConstantSheaf_associatedModuleFunctorOver Λ N
  have hxt : x.left ≫ c.π = t̄ := fiber_left_comp _ x
  refine ⟨bt, fun g ↦ A₁ (PreGaloisCategory.toAut (fiber t̄) π g), fun g ↦ hA₁ _,
    (c.associatedModuleFunctorOver Λ).obj N, hG, ⟨torsionGenericBasis U c χ' p₀ hp₀, fun σ ↦ ?_⟩,
    (Pi.basisFun Λ (Fin n)).map (c.stalkEquiv x.left hxt Λ N).symm, fun g ↦ ?_⟩
  · rw [toMatrix_torsionGenericBasis U c χ' p₀ hp₀ σ (ψ' (genericPathHom U σ))
      (galoisOverHom_left_comp_eq _ _ _ c x p₀ hp₀ hx₀ σ _ (hx (genericPathHom U σ))), hχ', hχ,
      hA₁gen]
  · ext i j
    have h := c.stalkEquiv_galoisAct x.left hxt Λ N hG x rfl g
      (ψ' (PreGaloisCategory.toAut (fiber t̄) π g))⁻¹
      (hx (PreGaloisCategory.toAut (fiber t̄) π g)) (Pi.single j 1)
    rw [inv_inv] at h
    rw [LinearMap.toMatrix_apply, Module.Basis.map_repr, Module.Basis.map_apply,
      LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_apply, Pi.basisFun_repr]
    refine (congrFun h i).trans ?_
    change (Matrix.mulVec (χ' _ : Matrix (Fin n) (Fin n) Λ) (Pi.single j 1)) i = _
    rw [Matrix.mulVec_single_one, hχ', hχ]
    rfl

end Model

/-- **The lattice-reduction model from the comparison through the fundamental group.**
`MonodromyLatticeEulerCharacteristicStatement` implies `LatticeReductionModelStatement`: the
sheaf of `exists_model_of_genericMatrices` on the open `U` of the curve, a smooth integral curve
over a finite field, is the model, and the comparison applied to `U` as a scheme over `k` gives
the equality of Euler characteristics. -/
theorem latticeReductionModelReduction : LatticeReductionModelReductionStatement.{u} := by
  intro hM k _ _ ℓ _ _ X _ _ _ _ _ U _ F E _ n b A hA Λ _ _ φ
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  have : CompactSpace (U : Scheme.{u}) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set X.left))
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : IsRegular (U : Scheme.{u}) := IsRegular.of_smooth (U.ι ≫ X.hom)
  have : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨π, _, _⟩ := exists_isFundamentalGroup
    (fieldGeometricPoint X.left.functionField (SeparableClosure X.left.functionField) ≫
      curveGenericPoint X.left U)
  obtain ⟨bt, A', hbt, G, hG, hb₀, bG, hbG⟩ :=
    exists_model_of_genericMatrices U ℓ F E n b A hA Λ φ π
  have : IsRegular (openOver X U).left := inferInstanceAs (IsRegular (U : Scheme.{u}))
  have : ConnectedSpace (openOver X U).left := inferInstanceAs (ConnectedSpace (U : Scheme.{u}))
  have : IsLocallyNoetherian (openOver X U).left :=
    inferInstanceAs (IsLocallyNoetherian (U : Scheme.{u}))
  exact ⟨G, hG, hb₀, hM k ℓ (openOver X U) F (SeparableClosure X.left.functionField) _ π E n bt A'
    hbt Λ φ G hG bG hbG⟩

end Langlands.Henniart.Laumon
