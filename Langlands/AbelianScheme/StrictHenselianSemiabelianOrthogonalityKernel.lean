import Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationStatement
import Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelStatement
import Langlands.AbelianScheme.NeronInertiaTateHomNaturality
import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.SplitSemiabelianTateRankStatement
import Langlands.AbelianScheme.SplitTorusAbelianHomZero
import Langlands.AbelianScheme.Tate.InvariantRationalPairingProof
import Langlands.AbelianScheme.Tate.PrimeAdicExactness
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Langlands.AbelianScheme.NeronTorusRank
import Langlands.LinearAlgebra.AugmentationSubmoduleRank
import Langlands.CommutativeAlgebra.StrictlyHenselianKummerUnits

/-! # The kernel form of the orthogonality theorem for semiabelian reduction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AbelianScheme

/-- The kernel form of Grothendieck's orthogonality theorem for semiabelian reduction. Let `W`
be a strictly Henselian discrete valuation ring with fraction field `L`, let `A` be an abelian
variety over `L` and `N` a Néron model of `A` over `W` whose geometric special identity
component is an extension of an abelian variety by a split torus
(`NeronModel.HasGeometricSemiabelianReduction`). Then `N` satisfies the kernel form of the
orthogonality theorem, `NeronModel.OrthogonalityKernel`. -/
def StrictHenselianSemiabelianOrthogonalityKernelStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A),
    N.HasGeometricSemiabelianReduction → N.OrthogonalityKernel

namespace NeronModel

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
  [Field L] [Algebra W L] [IsFractionRing W L] {A : AbelianScheme (Spec (.of L))}

/-- The kernel form of the orthogonality theorem for one relative identity component of the
geometric special fibre implies it for all of them: two relative identity components are
isomorphic over the special fibre (`IsRelativeIdentityComponent.iso`), and the specialization
isomorphisms correspond under that isomorphism (`inertiaInvariantTateEquiv_naturality` for the
identity of `A`). -/
theorem orthogonalityKernel_of_identityComponent (N : NeronModel W L A)
    {J₀ : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W))))}
    (i₀ : J₀ ⟶ N.geometricSpecialFibre)
    (hi₀ : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i₀))
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W))
      (B : AbelianScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
      (q : J₀ ⟶ B.toCommGroupScheme)
      (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
      (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
      (v : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu),
      (v : Tate.PrimeAdic.Rational A (Over.mk s) ℓ) ∈
          (⨆ g : FundamentalGroup s (geometricFiberFinite s),
            LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s
              (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)) →
        GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q)
            (N.inertiaInvariantTateEquiv s ℓ hℓ hu i₀ hi₀ v) = 0) :
    N.OrthogonalityKernel := by
  intro ℓ _ hℓ J i hi B q Ω _ _ s hu v hv
  let e := hi.iso hi₀
  let φ : J ⟶ J₀ := Additive.ofMul e.hom
  let ψ : J₀ ⟶ J := Additive.ofMul e.inv
  have hφ : φ ≫ i₀ = i ≫ (CommGroupScheme.baseChange (geometricSpecialPoint W)).map
      (𝟙 N.group) := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact congrArg Additive.ofMul (hi.iso_hom_comp hi₀)
  have hF : AbelianScheme.commHom (𝟙 A) ≫ N.genericIso.hom =
      N.genericIso.hom ≫ (CommGroupScheme.baseChange
        (NeronModelInfra.specGenericFibreInclusion W L)).map (𝟙 N.group) := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact Category.id_comp _
  have hnat := N.inertiaInvariantTateEquiv_naturality N s ℓ hℓ hu (𝟙 A) (𝟙 N.group) hF
    i hi i₀ hi₀ φ hφ v v (by
      rw [Tate.PrimeAdic.rationalMap_id, LinearMap.id_apply])
  have hφψ : φ ≫ ψ = 𝟙 J := congrArg Additive.ofMul e.hom_inv_id
  have hcomp := LinearMap.congr_fun (GroupScheme.Tate.PrimeAdic.rationalMap_comp
    (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom φ) (CommGroupScheme.groupHom (ψ ≫ q)))
    (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v)
  rw [LinearMap.comp_apply, hnat] at hcomp
  have hq : CommGroupScheme.groupHom (φ ≫ ψ ≫ q) = CommGroupScheme.groupHom q := by
    rw [← Category.assoc, hφψ, Category.id_comp]
  rw [show CommGroupScheme.groupHom φ ≫ CommGroupScheme.groupHom (ψ ≫ q) =
    CommGroupScheme.groupHom (φ ≫ ψ ≫ q) from rfl, hq] at hcomp
  rw [hcomp]
  exact h ℓ hℓ B (ψ ≫ q) Ω s hu v hv

end NeronModel

namespace StrictHenselianSemiabelianOrthogonalityKernel

open GroupScheme GroupScheme.Tate.PrimeAdic

section Injective

variable {S : Scheme.{u}} {G H : Grp (Over S)} [IsCommMonObj G.X] [IsCommMonObj H.X]
  (T : Over S) (p : ℕ) [Fact p.Prime]

/-- The Tate map of the trivial homomorphism vanishes. -/
theorem map_one_eq_zero : GroupScheme.Tate.PrimeAdic.map T p (1 : G ⟶ H) = 0 := by
  have h : GroupScheme.Tate.PrimeAdic.map T p (1 : G ⟶ H) =
      GroupScheme.Tate.PrimeAdic.map T p (1 : G ⟶ H) +
        GroupScheme.Tate.PrimeAdic.map T p (1 : G ⟶ H) := by
    rw [← GroupScheme.Tate.PrimeAdic.map_mul, mul_one]
  simpa using h

/-- A homomorphism of commutative group objects that is a monomorphism of the underlying
objects induces an injective map of integral Tate modules. -/
theorem map_injective_of_mono (f : G ⟶ H) [Mono f.hom.hom] :
    Function.Injective (GroupScheme.Tate.PrimeAdic.map T p f) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  apply Subtype.ext
  funext n
  apply GroupScheme.Tate.toSection_injective G T (p ^ n)
  change (Additive.toMul (x.val n)).val = 1
  have h2 : (Additive.toMul (x.val n)).val ≫ f.hom.hom = 1 :=
    congrArg (fun z : Integral H T p => (Additive.toMul (z.val n)).val) hx
  apply (cancel_mono f.hom.hom).mp
  rw [h2, MonObj.one_comp]

/-- A homomorphism of commutative group objects that is a monomorphism of the underlying
objects induces an injective map of rational Tate modules, since `ℚ_[p]` is flat over
`ℤ_[p]`. -/
theorem rationalMap_injective_of_mono (f : G ⟶ H) [Mono f.hom.hom] :
    Function.Injective (rationalMap T p f) := by
  have := padic_flat p
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (map_injective_of_mono T p f)

end Injective

section Torus

variable (k : Type u) [Field k] (I : Type u) [Fintype I] (p : ℕ) [Fact p.Prime]

/-- The integral Tate map from a family of Tate vectors of `𝔾_m` to the Tate module of the
split torus `𝔾_m^I`, the sum of the Tate maps of the coordinate cocharacters. -/
def torusCoordinates :
    (I → Integral (Gm (Spec (CommRingCat.of k))).toGrp (Over.mk (𝟙 _)) p) →ₗ[ℤ_[p]]
      Integral (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I).toGrp
        (Over.mk (𝟙 _)) p :=
  ∑ i, (GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) p
    (CommGroupScheme.groupHom (splitTorus.single _ I i))).comp (LinearMap.proj i)

/-- The Tate maps of the coordinate characters recover the coordinates. -/
theorem map_proj_torusCoordinates
    (x : I → Integral (Gm (Spec (CommRingCat.of k))).toGrp (Over.mk (𝟙 _)) p) (j : I) :
    GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) p
        (CommGroupScheme.groupHom (splitTorus.proj _ I j)) (torusCoordinates k I p x) = x j := by
  classical
  have key : ∀ i : I,
      GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) p
          (CommGroupScheme.groupHom (splitTorus.proj _ I j))
        (GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) p
          (CommGroupScheme.groupHom (splitTorus.single _ I i)) (x i)) =
      if i = j then x i else 0 := fun i => by
    rw [← LinearMap.comp_apply, ← GroupScheme.Tate.PrimeAdic.map_comp]
    change GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) p
      (CommGroupScheme.groupHom (splitTorus.single _ I i ≫ splitTorus.proj _ I j)) (x i) = _
    rw [splitTorus.single_comp_proj]
    split_ifs with h
    · exact congrArg (fun φ => φ (x i)) (GroupScheme.Tate.PrimeAdic.map_id (Over.mk (𝟙 _)) p)
    · exact congrArg (fun φ => φ (x i))
        (map_one_eq_zero (G := (Gm (Spec (CommRingCat.of k))).toGrp)
          (H := (Gm (Spec (CommRingCat.of k))).toGrp) (Over.mk (𝟙 _)) p)
  simp only [torusCoordinates, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [map_sum]
  exact (Finset.sum_congr rfl fun i _ => key i).trans (Fintype.sum_ite_eq' j x)

/-- The coordinate map into the Tate module of a split torus is injective. -/
theorem torusCoordinates_injective : Function.Injective (torusCoordinates k I p) := by
  intro x y h
  funext j
  rw [← map_proj_torusCoordinates k I p x j, ← map_proj_torusCoordinates k I p y j, h]

/-- Over a separably closed field in which `p` is invertible, the rational span of a family of
`|I|` Tate vectors of `𝔾_m` has dimension `|I|`. -/
theorem finrank_torusCoordinates_domain [IsSepClosed k] (hp : (p : k) ≠ 0) :
    FiniteDimensional ℚ_[p]
        (ℚ_[p] ⊗[ℤ_[p]] (I → Integral (Gm (Spec (CommRingCat.of k))).toGrp
          (Over.mk (𝟙 _)) p)) ∧
      Module.finrank ℚ_[p]
        (ℚ_[p] ⊗[ℤ_[p]] (I → Integral (Gm (Spec (CommRingCat.of k))).toGrp
          (Over.mk (𝟙 _)) p)) = Fintype.card I := by
  obtain ⟨e⟩ := nonempty_gm_integralEquiv p k hp
  let E := LinearEquiv.baseChange ℤ_[p] ℚ_[p] _ _ (LinearEquiv.piCongrRight fun _ : I => e)
  obtain ⟨h1, h2⟩ := finrank_baseChange_pi p I
  refine ⟨LinearEquiv.finiteDimensional E.symm, ?_⟩
  rw [E.finrank_eq, h2, Nat.card_eq_fintype_card]

end Torus

end StrictHenselianSemiabelianOrthogonalityKernel

open StrictHenselianSemiabelianOrthogonalityKernel in
/-- The kernel form of the orthogonality theorem for semiabelian reduction follows from the
inclusion of the toric part in the augmentation submodule
(`StrictHenselianToricKernelAugmentationStatement`) and the rank `2 n - μ` of the Tate module
of a semiabelian variety (`SplitSemiabelianTateRankStatement`). The preimage of the Tate module
of the torus under the specialization isomorphism lies in `I` and has dimension `μ`, which is
also the dimension of `I` by the invariant Weil pairing; so it is `I`, and every map from the
torus to an abelian variety is zero. -/
theorem strictHenselianSemiabelianOrthogonalityKernel_of_toricKernelAugmentation
    (hD1 : StrictHenselianToricKernelAugmentationStatement.{u})
    (hrank : SplitSemiabelianTateRankStatement.{u}) :
    StrictHenselianSemiabelianOrthogonalityKernelStatement.{u} := by
  intro W L _ _ _ _ _ _ _ _ A N hN
  obtain ⟨J, i, hi, ⟨P⟩⟩ := hN
  refine N.orthogonalityKernel_of_identityComponent i hi ?_
  intro ℓ _ hℓ B q Ω _ _ s hu v hv
  classical
  let k := AlgebraicClosure (ResidueField W)
  -- `ℓ` is invertible in the algebraically closed residue field and in `L`.
  have hℓk : (ℓ : k) ≠ 0 := by
    have h := (hℓ.map (residue W)).map
      (algebraMap (ResidueField W) (AlgebraicClosure (ResidueField W)))
    simp only [map_natCast] at h
    exact h.ne_zero
  have hℓL : IsUnit ((ℓ : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)) := by
    simpa using hu 1
  -- The Tate module of `A` has dimension `2 g`.
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A
  have hA := Tate.PrimeAdic.geometricPrimeAdicRank _ A g hg ℓ hℓL Ω s
  have : FiniteDimensional ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) := hA.2.1
  -- The identity component `J` is smooth of relative dimension `g`.
  have hG : SmoothOfRelativeDimension g N.geometricSpecialFibre.X.hom := by
    have := N.smoothOfRelativeDimension hg
    exact (inferInstance : SmoothOfRelativeDimension g
      (Limits.pullback.snd N.group.X.hom (geometricSpecialPoint W)))
  have : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left := hi.isOpenImmersion
  have hJ : SmoothOfRelativeDimension g J.X.hom := by
    rw [← Over.w (CommGroupScheme.groupHom i).hom.hom]
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + g)
        ((CommGroupScheme.groupHom i).hom.hom.left ≫ N.geometricSpecialFibre.X.hom))
  have hrankJ := (hrank k ℓ hℓk J g hJ P).2
  -- The augmentation submodule `I` has dimension `μ`.
  have hroots : ∀ m : ℕ, ∃ ζ : L, IsPrimitiveRoot ζ (ℓ ^ m) := fun m => by
    have hm : IsUnit ((ℓ ^ m : ℕ) : W) := by
      rw [Nat.cast_pow]
      exact hℓ.pow m
    obtain ⟨ζ, hζ⟩ := CommutativeAlgebra.StrictlyHenselianKummerUnits.exists_isPrimitiveRoot hm
      (pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero)
    exact ⟨algebraMap W L ζ, hζ.map_of_injective (IsFractionRing.injective W L)⟩
  obtain ⟨β, hβnd, hβ⟩ := Tate.PrimeAdic.invariantRationalPairing L A ℓ hroots Ω s hu
  let ρ := Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
    torsionFiniteEtale A ℓ hu
  let Iaug : Submodule ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) :=
    ⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)
  have hIV := LinearAlgebra.finrank_augmentation_add_finrank_fixed ρ β hβ hβnd.2
  let sp := N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi
  have hsp : Module.finrank ℚ_[ℓ]
      (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1) :
        Submodule ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ)) =
      Module.finrank ℚ_[ℓ] (GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ) :=
    sp.finrank_eq
  have hIdim : Module.finrank ℚ_[ℓ] Iaug = P.torusRank := by
    have h2 : Module.finrank ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) = 2 * g := hA.2.2
    have h3 : Module.finrank ℚ_[ℓ] Iaug +
        Module.finrank ℚ_[ℓ] (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1) :
          Submodule ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ)) =
        Module.finrank ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) := hIV
    have h4 : Module.finrank ℚ_[ℓ]
        (GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ) + P.torusRank =
          2 * g := hrankJ
    omega
  -- The torus inside `J`.
  let I' := ULift.{u} (Fin P.torusRank)
  let qP := CommGroupScheme.groupHom P.quotientMap
  let e := CommGroupScheme.groupIso P.torusIso
  let t : GroupScheme.splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I' ⟶ J :=
    Additive.ofMul (e.hom ≫ GroupScheme.kernelι qP)
  have : IsIso e.hom.hom.hom.left :=
    ((Grp.forget (Over (Spec (CommRingCat.of k)))) ⋙
      Over.forget (Spec (CommRingCat.of k))).map_isIso e.hom
  have htmono : Mono (CommGroupScheme.hom t) := by
    change Mono (e.hom.hom.hom.left ≫ (GroupScheme.kernelι qP).hom.hom.left)
    infer_instance
  have : Mono (CommGroupScheme.groupHom t).hom.hom :=
    (Over.forget _).mono_of_mono_map htmono
  -- Every homomorphism from the torus to `B` vanishes.
  have hZ : t ≫ q = 0 := splitTorusAbelianHomZero k I' B (t ≫ q)
  -- The rational Tate module of the torus, through the specialization isomorphism, is `I`.
  let C := torusCoordinates k I' ℓ
  let Ψ : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (I' → GroupScheme.Tate.PrimeAdic.Integral
      (GroupScheme.Gm (Spec (CommRingCat.of k))).toGrp (Over.mk (𝟙 _)) ℓ)) →ₗ[ℚ_[ℓ]]
      Tate.PrimeAdic.Rational A (Over.mk s) ℓ :=
    (Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu).subtype
      ∘ₗ sp.symm.toLinearMap ∘ₗ
      GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom t)
      ∘ₗ C.baseChange ℚ_[ℓ]
  have hΨinj : Function.Injective Ψ := by
    have := GroupScheme.Tate.PrimeAdic.padic_flat ℓ
    exact (Submodule.injective_subtype _).comp (sp.symm.injective.comp
      ((rationalMap_injective_of_mono _ ℓ _).comp
        (Module.Flat.lTensor_preserves_injective_linearMap _
          (torusCoordinates_injective k I' ℓ))))
  have hD := hD1.identityComponent W L A N ℓ hℓ J i hi P.torusRank t htmono Ω s hu
  have hΨI : LinearMap.range Ψ ≤ Iaug := by
    rintro _ ⟨x, rfl⟩
    exact hD _
  obtain ⟨hfinD, hrankD⟩ := finrank_torusCoordinates_domain k I' ℓ hℓk
  have hrange : Module.finrank ℚ_[ℓ] (LinearMap.range Ψ) = P.torusRank := by
    rw [LinearMap.finrank_range_of_inj hΨinj, hrankD]
    simp [I']
  have heq : LinearMap.range Ψ = Iaug :=
    Submodule.eq_of_le_of_finrank_eq hΨI (by rw [hrange, hIdim])
  have hvΨ : (v : Tate.PrimeAdic.Rational A (Over.mk s) ℓ) ∈ LinearMap.range Ψ := by
    rw [heq]
    exact hv
  obtain ⟨x, hx⟩ := hvΨ
  let w : GroupScheme.Tate.PrimeAdic.Rational
      (GroupScheme.splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I').toGrp
      (Over.mk (𝟙 _)) ℓ := C.baseChange ℚ_[ℓ] x
  have hv' : sp.symm (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
      (CommGroupScheme.groupHom t) w) = v := Subtype.ext hx
  change GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q)
    (sp v) = 0
  rw [← hv', sp.apply_symm_apply]
  have hcomp := LinearMap.congr_fun (GroupScheme.Tate.PrimeAdic.rationalMap_comp
    (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom t) (CommGroupScheme.groupHom q)) w
  rw [LinearMap.comp_apply] at hcomp
  rw [← hcomp]
  change GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
    (CommGroupScheme.groupHom (t ≫ q)) w = 0
  rw [hZ]
  exact LinearMap.congr_fun (GroupScheme.Tate.PrimeAdic.rationalMap_one
    (G := (GroupScheme.splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I').toGrp)
    (H := B.toCommGroupScheme.toGrp) (Over.mk (𝟙 _)) ℓ) w

end Langlands.AbelianScheme
