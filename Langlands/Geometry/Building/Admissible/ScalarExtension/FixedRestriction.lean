import Langlands.Geometry.Building.QuasiSplitIntegerApartmentExistenceProof
import Langlands.Geometry.Building.IntegerOmegaApartmentUniqueness
import Langlands.Geometry.Building.UnramifiedOmegaGaloisStable
import Langlands.Geometry.Building.RootFunctionFieldEquivariance

/-! # Restriction of a fixed split apartment point to a supplied apartment class -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.BruhatTits Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] (s : S ⟶ T) (t : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap k ℓ
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "Gℓ" => baseChanged k ℓ G
local notation "iℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i
local notation "tℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) t
local notation "sℓ" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s
local notation "aℓ" a => characterLattice.baseChange b S a

private instance extendedAffine : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

private instance extendedSmooth : Smooth (Gℓ).X.hom := by
  change Smooth (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

attribute [local instance] rootsGaloisAction

/-- The torus-then-field restriction of a Galois-fixed point of the split apartment
belongs to the supplied integer apartment whenever the orders agree on base units. -/
theorem KPApartmentData.torusFieldRestricted_mem_of_galoisFixed
    [FiniteDimensional k ℓ] [IsGalois k ℓ]
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom] [LocallyOfFiniteType G.X.hom]
    [Mono (tℓ).hom.hom.left]
    (v : Valuation k (WithZero (Multiplicative ℤ)))
    (hv : ∃ a : kˣ, IntegerValuation.order v a ≠ 0)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hcomp : CommGroupScheme.groupHom s ≫ t = i) (htc : IsClosedSubgroup t)
    (ht : (torusCentralizer i).IsRepresentedBy t)
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus (Tℓ).toGrp)
    (htℓ : IsMaximalTorus (T := Tℓ) tℓ)
    (hE : RelativeRoot.HasOppositeFactorPairs (T := Tℓ) tℓ)
    (ω : ℓˣ →* Multiplicative ℝ)
    (hωσ : ∀ (σ : ℓ ≃ₐ[k] ℓ) (a : ℓˣ), (ω (Units.map σ.toMonoidHom a)).toAdd = (ω a).toAdd)
    (hωext : ∀ a : kˣ, (ω (Units.map (algebraMap k ℓ).toMonoidHom a)).toAdd =
      IntegerValuation.order v a)
    (D : KPApartmentData (S := Tℓ) tℓ (fun a => (ω a).toAdd)) (x : D.Apartment)
    (hfix : ∀ σ : ℓ ≃ₐ[k] ℓ, RootFunctionFamily.galoisAction k ℓ T G σ x.val = x.val)
    {Q : KPApartmentData i (IntegerValuation.order v)} {C : CentralizerDatum i}
    (hQ : IntegerValuation.IsOmegaCompatible v Q C) :
    torusFieldRestrictedRootFunctionFamily (G := G) (T := Tℓ) (j := tℓ) hS hT hE
      x.isValuation sℓ ∈ Q.carrier := by
  classical
  have : Algebra.IsAlgebraic k ℓ := Algebra.IsAlgebraic.of_finite k ℓ
  have hGℓ : IsConnectedReductive Gℓ := hG.baseChange_of_algebraicExtension (K := ℓ)
  have hfactor : CommGroupScheme.groupHom sℓ ≫ tℓ = iℓ := by
    rw [← hcomp, Functor.map_comp]
    rfl
  have : Mono (CommGroupScheme.groupHom sℓ ≫ tℓ).hom.hom.left := by
    rw [hfactor]
    infer_instance
  have : IsAffine T.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : IsClosedImmersion t.hom.hom.left := htc
  have : Mono t.hom.hom.left := inferInstance
  have hf : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ t) := hcomp ▸ hi
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ t)).IsRepresentedBy t := hcomp ▸ ht
  have hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s) :=
    (hf.of_comp htc).isLargestSplitSubtorus
  have hnorm := mem_normalizerPoints_of_torusCentralizer i t ht
  have hEbase : RelativeRoot.HasOppositeFactorPairs i :=
    (RelativeRoot.hasRankOneFactorization_iff_hasOppositeFactorPairs i hS).mp
      (rootRankOneFactorization k G hG S i hi)
  obtain ⟨J, _, P, hP, hred⟩ := rootDatumExistence ℓ Gℓ hGℓ Tℓ hT tℓ htℓ
  have : P.IsReduced := hred
  have hzero : ∀ χ ∈ relativeRoots (T := Tℓ) tℓ, sℓ ≫ χ ≠ 0 := fun χ hχ =>
    root_restrict_ne_zero_of_torusCentralizer k ℓ s t hS hT hcent ⟨χ, hχ⟩
  have horbit (a : characterLattice S) (χ ψ : characterLattice Tℓ)
      (hχ : χ ∈ relativeRoots (T := Tℓ) tℓ) (hψ : ψ ∈ relativeRoots (T := Tℓ) tℓ)
      (hχa : sℓ ≫ χ = aℓ a) (hψa : sℓ ≫ ψ = aℓ a) :
      ∃ σ : ℓ ≃ₐ[k] ℓ, characterLattice.galoisRepresentation k ℓ T σ χ = ψ := by
    have hχfiber : (⟨χ, hχ⟩ : roots (T := Tℓ) tℓ) ∈ rootRestrictionFiber k ℓ t s a := hχa
    have horb := rootOrbit_eq_restrictionFiber_of_torusCentralizer k ℓ s t hf htc hcent hT hP a hχfiber
    have hmem : (⟨ψ, hψ⟩ : roots (T := Tℓ) tℓ) ∈
        MulAction.orbit (ℓ ≃ₐ[k] ℓ) (⟨χ, hχ⟩ : roots (T := Tℓ) tℓ) := horb ▸ hψa
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp hmem
    exact ⟨σ, congrArg Subtype.val hσ⟩
  let R := torusFieldRestrictedRootFunctionFamily (G := G) (T := Tℓ) (j := tℓ) hS hT hE
    x.isValuation sℓ
  have hshift := torusFieldOriginalPointShifts_of_galoisFixed i s t hS hT hE D x hfix hfactor hs hnorm
  have hopposite : ∀ a ∈ relativeRoots i, ∀ g ∈ rootGroupPoints i a, g ≠ 1 →
      ∀ g' ∈ rootGroupPoints i (-a), ∀ g'' ∈ rootGroupPoints i (-a),
        g' * g * g'' ∈ normalizerPoints i → R (-a) g' + R a g = 0 := by
    intro a ha g hg hg1 g' hg' g'' hg'' hN
    by_cases h2a : (2 : ℤ) • a ∈ relativeRoots i
    · have h2a' : 2 • a ∈ relativeRoots i := by
        rwa [two_zsmul, ← two_nsmul] at h2a
      exact torusFieldRestrictedRootFunctionFamily_opposite_of_two_mem s t i hS hT hG hi
        hcomp htc ht hGℓ htℓ hE D x hfix hfactor hP ha h2a' hg hg1 hg' hg'' hN
    · exact torusFieldRestrictedRootFunctionFamily_opposite_of_two_not_mem s t i hS hT hE
        x.isValuation hfix hfactor hP hzero hnorm hEbase ha h2a
        (fun χ hχ ψ hψ => horbit a χ ψ hχ hψ) hg hg1 hg' hg'' hN
  obtain ⟨a, ha⟩ := hv
  have hval : IsRootDatumValuation i R :=
    (torusFieldRestrictedValuationOfOriginalPointShifts i hS hT hE x.isValuation sℓ
      hfactor hEbase ω x.isSplitTorusCompatible ⟨a, by rwa [hωext]⟩ hshift hopposite).2
  have hcompat : IsSplitTorusCompatible i (IntegerValuation.order v) R := by
    have h := torusFieldRestrictedRootFunctionFamily_isSplitTorusCompatible i hS hT hE
      x.isValuation sℓ hfactor ω x.isSplitTorusCompatible
    rwa [funext hωext] at h
  have hN : ∀ n : normalizerPoints i, ∃ w : V S, n • R = w +ᵥ R :=
    (torusFieldOriginalPointShifts_iff i hS hT hE x.isValuation sℓ hfactor).mp hshift
  let E := KPApartmentData.ofNormalizerShifts (IntegerValuation.order v) R hval hcompat hN
  have hRmem : R ∈ E.carrier := AddAction.mem_orbit_self R
  have hbij := Cartan.restrictionEvaluation_bijective_of_torusCentralizer hG hi htc ht hcomp
  let C' : CentralizerDatum i := ⟨T.toGrp, t, CommGroupScheme.groupHom s, htc, ht, hcomp, hbij⟩
  have hadd (a a' : ℓˣ) : (ω (a * a')).toAdd = (ω a).toAdd + (ω a').toAdd := by
    rw [map_mul, toAdd_mul]
  have hEcompat : IntegerValuation.IsOmegaCompatible v E C' :=
    (IntegerValuation.isOmegaCompatible_iff_of_mem hRmem).mpr
      (torusFieldRestricted_isCentralizerCompatible i s t v hS hT hE hadd hωσ hωext
        x.isValuation x.isSplitTorusCompatible hfactor hs ht hbij)
  have heq : E = Q := (hEcompat.of_centralizerDatum v C).eq_of_isMaximalSplitTorus hQ hG hi
  exact heq ▸ hRmem

/-- Torus-then-field restriction intertwines the normalizer action when the
original normalizer point also extends to a normalizer point of the large torus. -/
theorem torusFieldRestrictedRootFunctionFamily_normalizer_smul [Mono (tℓ).hom.hom.left]
    (hfactor : CommGroupScheme.groupHom sℓ ≫ tℓ = iℓ)
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus (Tℓ).toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs (T := Tℓ) tℓ)
    {φ : RootFunctionFamily Tℓ Gℓ} (hφ : IsRootDatumValuation (S := Tℓ) tℓ φ)
    (n : normalizerPoints i) (nT : normalizerPoints (T := Tℓ) tℓ)
    (hn : (nT : rationalPoints Gℓ) = rationalExtend k ℓ G (n : rationalPoints G)) :
    torusFieldRestrictedRootFunctionFamily (G := G) (T := Tℓ) (j := tℓ) hS hT hE
        (hφ.normalizer_smul nT) sℓ =
      n • torusFieldRestrictedRootFunctionFamily (G := G) (T := Tℓ) (j := tℓ) hS hT hE hφ sℓ := by
  have : Mono (CommGroupScheme.groupHom sℓ ≫ tℓ).hom.hom.left := by
    rw [hfactor]
    infer_instance
  let nS : normalizerPoints (CommGroupScheme.groupHom sℓ ≫ tℓ) :=
    ⟨rationalExtend k ℓ G (n : rationalPoints G), by
      rw [hfactor]
      exact (normalizerPointsFieldExtend (K := ℓ) i n).property⟩
  unfold torusFieldRestrictedRootFunctionFamily
  rw [torusRestrictedRootFunctionFamily_normalizer_smul sℓ nS nT hn.symm (hS.baseChange b) hT hE hφ,
    RootFunctionFamily.smul_eq_of_map_eq hfactor nS (normalizerPointsFieldExtend (K := ℓ) i n) rfl,
    RootFunctionFamily.fieldRestrict_normalizer i]

end Langlands.Geometry.Building
