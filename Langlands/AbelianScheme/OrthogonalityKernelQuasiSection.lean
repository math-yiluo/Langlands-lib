import Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelStatement
import Langlands.AbelianScheme.NeronInertiaTateHomNaturality
import Langlands.AbelianScheme.NeronModelHomExtension
import Langlands.AbelianScheme.Tate.RationalPrimeQuasiSection
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.IntegralModel.RelativeComponentConstruction
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothExistenceProof

/-! # The kernel form of the orthogonality theorem passes to quotients with a quasi-section -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

namespace NeronModel

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]

/-- The geometric special fibre of a Néron model has a relative identity component. -/
theorem exists_identityComponent {A : AbelianScheme (Spec (CommRingCat.of L))}
    (N : NeronModel W L A) :
    ∃ (J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W)))))
      (i : J ⟶ N.geometricSpecialFibre),
      GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
        (CommGroupScheme.groupHom i) := by
  have : Smooth N.group.X.hom := N.property.smooth
  have hGsm : Smooth N.geometricSpecialFibre.X.hom := by
    change Smooth (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  obtain ⟨H, j, hj, -, -⟩ := GroupScheme.RelativeIdentityComponent.smoothExistence _
    N.geometricSpecialFibre.toGrp hGsm
  have : Mono j.hom.hom := hj.mono_hom
  have : IsCommMonObj H.X := GroupScheme.isCommMonObj_of_mono j
  exact ⟨{ toGrp := H }, Additive.ofMul j, hj⟩

end NeronModel

namespace OrthogonalityKernelQuasiSection

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω]
  (s : Spec (.of Ω) ⟶ S) (hfin : ∀ Y : Cover S, Finite (Fiber s Y))
  (htor : TorsionFiniteEtaleStatement.{u}) {A B : AbelianScheme S}
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))

/-- The rational Tate map of a homomorphism of abelian schemes maps monodromy-fixed vectors to
monodromy-fixed vectors. -/
theorem rationalMap_mem_rationalFixed (f : A ⟶ B) (v : Tate.PrimeAdic.Rational A (Over.mk s) p)
    (hv : v ∈ Tate.PrimeAdic.rationalFixed s hfin htor A p hu) :
    Tate.PrimeAdic.rationalMap (Over.mk s) p f v ∈
      Tate.PrimeAdic.rationalFixed s hfin htor B p hu := by
  rw [Tate.PrimeAdic.mem_rationalFixed] at hv ⊢
  intro g
  rw [Tate.PrimeAdic.rationalMonodromy_map, hv g]

/-- The rational Tate map of a homomorphism of abelian schemes maps the augmentation submodule
`⨆ g, range (ρ g - 1)` of the monodromy representation into that of the target. -/
theorem rationalMap_mem_augmentation (f : A ⟶ B) (v : Tate.PrimeAdic.Rational A (Over.mk s) p)
    (hv : v ∈ ⨆ g : FundamentalGroup s hfin,
      LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s hfin htor A p hu
        g).toLinearMap - 1)) :
    Tate.PrimeAdic.rationalMap (Over.mk s) p f v ∈ ⨆ g : FundamentalGroup s hfin,
      LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s hfin htor B p hu
        g).toLinearMap - 1) := by
  have hle : Submodule.map (Tate.PrimeAdic.rationalMap (Over.mk s) p f)
      (⨆ g : FundamentalGroup s hfin,
        LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s hfin htor A p hu
          g).toLinearMap - 1)) ≤
      ⨆ g : FundamentalGroup s hfin,
        LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s hfin htor B p hu
          g).toLinearMap - 1) := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun g => ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨Tate.PrimeAdic.rationalMap (Over.mk s) p f x, ?_⟩
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.coe_coe]
    exact congrArg (· - Tate.PrimeAdic.rationalMap (Over.mk s) p f x)
      (Tate.PrimeAdic.rationalMonodromy_map s hfin htor p hu f g x)
  exact hle (Submodule.mem_map_of_mem hv)

end OrthogonalityKernelQuasiSection

namespace NeronModel

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
  [Field L] [Algebra W L] [IsFractionRing W L]

open OrthogonalityKernelQuasiSection in
/-- **The kernel form of the orthogonality theorem passes to quotients with a quasi-section.**
Let `f : C ⟶ A` and `g : A ⟶ C` be homomorphisms of abelian varieties over `L` with
`g ≫ f = n • 𝟙 A` for a positive integer `n`. If a Néron model of `C` satisfies
`OrthogonalityKernel`, so does every Néron model of `A`. -/
theorem orthogonalityKernel_of_comp_eq_nsmul {C A : AbelianScheme (Spec (CommRingCat.of L))}
    (NC : NeronModel W L C) (NA : NeronModel W L A) (f : C ⟶ A) (g : A ⟶ C) {n : ℕ}
    (hn : 0 < n) (hgf : g ≫ f = n • 𝟙 A) (hC : NC.OrthogonalityKernel) :
    NA.OrthogonalityKernel := by
  intro ℓ _ hℓ J i hi B q Ω _ _ s hu v hv
  obtain ⟨JC, iC, hiC⟩ := NC.exists_identityComponent
  obtain ⟨F, hF⟩ := NeronModel.exists_hom_extension NC NA f
  obtain ⟨φ, hφ⟩ := NeronModel.exists_identityComponent_comp_eq F iC hiC i hi
  -- The image `u` of `v` in the Tate module of `C`.
  let u : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale C ℓ hu :=
    ⟨Tate.PrimeAdic.rationalMap (Over.mk s) ℓ g v,
      rationalMap_mem_rationalFixed s _ _ ℓ hu g v v.2⟩
  have huI := rationalMap_mem_augmentation s (geometricFiberFinite s) torsionFiniteEtale ℓ hu
    g v hv
  have hk := hC ℓ hℓ JC iC hiC B (φ ≫ q) Ω s hu u huI
  -- The image of `u` in the Tate module of `A` is `n • v`.
  have hfu : ((n • v : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s)
      torsionFiniteEtale A ℓ hu) : Tate.PrimeAdic.Rational A (Over.mk s) ℓ) =
      Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f u := by
    change n • (v : Tate.PrimeAdic.Rational A (Over.mk s) ℓ) =
      Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f (Tate.PrimeAdic.rationalMap (Over.mk s) ℓ g v)
    rw [← LinearMap.comp_apply, ← Tate.PrimeAdic.rationalMap_comp, hgf,
      Tate.PrimeAdic.rationalMap_nsmul, Tate.PrimeAdic.rationalMap_id, LinearMap.smul_apply,
      LinearMap.id_apply]
  have hnat := NC.inertiaInvariantTateEquiv_naturality NA s ℓ hℓ hu f F hF iC hiC i hi φ hφ u
    (n • v) hfu
  have hcomp := LinearMap.congr_fun (GroupScheme.Tate.PrimeAdic.rationalMap_comp
    (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom φ) (CommGroupScheme.groupHom q))
    (NC.inertiaInvariantTateEquiv s ℓ hℓ hu iC hiC u)
  rw [LinearMap.comp_apply, hnat, map_nsmul, map_nsmul] at hcomp
  have hzero : n • GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
      (CommGroupScheme.groupHom q) (NA.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v) = 0 := by
    exact hcomp.symm.trans hk
  rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

end NeronModel

/-- The kernel form of Grothendieck's orthogonality theorem passes to quotients with a
quasi-section: over the fraction field `L` of a strictly Henselian discrete valuation ring `W`,
let `f : C ⟶ A` and `g : A ⟶ C` be homomorphisms of abelian varieties with `g ≫ f = n • 𝟙 A`
for a positive integer `n`. If a Néron model of `C` satisfies `NeronModel.OrthogonalityKernel`,
so does every Néron model of `A`. -/
def OrthogonalityKernelQuasiSectionStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (C A : AbelianScheme (Spec (CommRingCat.of L)))
    (NC : NeronModel W L C) (NA : NeronModel W L A) (f : C ⟶ A) (g : A ⟶ C) (n : ℕ),
    0 < n → g ≫ f = n • 𝟙 A → NC.OrthogonalityKernel → NA.OrthogonalityKernel

/-- Proof of `OrthogonalityKernelQuasiSectionStatement`, by
`NeronModel.orthogonalityKernel_of_comp_eq_nsmul`. -/
theorem orthogonalityKernelQuasiSection : OrthogonalityKernelQuasiSectionStatement.{u} := by
  intro W L _ _ _ _ _ _ _ _ C A NC NA f g n hn hgf hC
  exact NeronModel.orthogonalityKernel_of_comp_eq_nsmul NC NA f g hn hgf hC

end Langlands.AbelianScheme
