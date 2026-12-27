import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.Rigid.RefinedDatum
import Langlands.Endoscopy.Rigid.IsocrystalFactorLattice
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximalProof
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.Endoscopy.TransferFactor.TorusTransportWeyl

/-! # Canonical projections from cocharacters of maximal tori to `π₁` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme AlgebraicFundamentalGroup
open TransferFactor _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Projection

variable {H : GroupScheme (Spec (CommRingCat.of F))}

/-- The presentation of `π₁(H)` built on the maximal torus `j : T → H`, with the derived subgroup
and simply connected cover of the chosen presentation. -/
def torusChoice (hH : IsConnectedReductive H) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ H) (hj : IsMaximalTorus j) : Choice F H where
  torus := T
  inclusion := j
  isMaximal := hj
  derived := (chosenChoice F H hH).derived
  cover := (chosenChoice F H hH).cover
  derivedInclusion := (chosenChoice F H hH).derivedInclusion
  covering := (chosenChoice F H hH).covering
  isCover := (chosenChoice F H hH).isCover

variable [IsSepClosure F K]

/-- A canonical projection `X_*(T_K) → π₁(H)` for a maximal torus `j` is the quotient map of the
presentation built on `j`, followed by the canonical comparison with the chosen presentation. -/
theorem IsTorusProjection.eq_comparison {hH : IsConnectedReductive H}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ H} (hj : IsMaximalTorus j)
    {p : Ylat F K T →ₗ[ℤ] fundamentalGroup F H K hH} (hp : IsTorusProjection hH j p)
    (ν : Ylat F K T) :
    p ν = (torusChoice hH j hj).comparison K (chosenChoice F H hH)
      ((torusChoice hH j hj).projection K ν) := by
  obtain ⟨g, e, he, hpe⟩ := hp
  rw [hpe]
  exact ((((algebraicFundamentalGroupComparison F K H hH).1 (torusChoice hH j hj)
    (chosenChoice F H hH)).2.2.2.2 g e he ν)).symm

/-- The canonical projection of a maximal torus does not depend on the conjugator. -/
theorem IsTorusProjection.unique {hH : IsConnectedReductive H}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ H} (hj : IsMaximalTorus j)
    {p p' : Ylat F K T →ₗ[ℤ] fundamentalGroup F H K hH} (hp : IsTorusProjection hH j p)
    (hp' : IsTorusProjection hH j p') : p = p' :=
  LinearMap.ext fun ν => by rw [hp.eq_comparison hj, hp'.eq_comparison hj]

/-- An isomorphism of commutative group schemes, as an isomorphism of the underlying group
schemes. -/
def commGroupSchemeGrpIso {S : Scheme.{u}} {T T' : CommGroupScheme S} (e : T ≅ T') :
    T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg Additive.toMul e.hom_inv_id
  inv_hom_id := congrArg Additive.toMul e.inv_hom_id

omit [IsSepClosure F K] in
/-- A homomorphism `j : T → H` that admits a canonical projection is a maximal torus: over `K`
it is conjugate to the maximal torus of the chosen presentation, and closed immersions descend
along `Spec K → Spec F`. -/
theorem IsTorusProjection.isMaximalTorus {hH : IsConnectedReductive H}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ H}
    {p : Ylat F K T →ₗ[ℤ] fundamentalGroup F H K hH} (hp : IsTorusProjection hH j p) :
    IsMaximalTorus j := by
  obtain ⟨g, e, he, -⟩ := hp
  have : Smooth H.X.hom := hH.smooth
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have hbK := (maximalTorusBaseChange F K H (chosenChoice F H hH).torus
    (chosenChoice F H hH).inclusion (chosenChoice F H hH).isMaximal.1
    (chosenChoice F H hH).isMaximal.2.1).mp (chosenChoice F H hH).isMaximal
  have hjK : (GroupScheme.baseChange (algebraBaseMap F K)).map j =
      (commGroupSchemeGrpIso e).hom ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map (chosenChoice F H hH).inclusion ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso g).symm.hom) := by
    rw [← Category.assoc]
    change _ = (CommGroupScheme.groupHom e.hom ≫ _) ≫ _
    rw [← he, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
  have hmaxK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map j) := by
    rw [hjK]
    exact (hbK.comp_iso _).iso_comp _
  have : Flat (algebraBaseMap F K) := TorusExistence.flat_algebraBaseMap K
  have : Surjective (algebraBaseMap F K) := TorusExistence.surjective_algebraBaseMap K
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.fst H.X.hom (algebraBaseMap F K)) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hK : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map j).hom.hom.left :=
    hmaxK.2.1
  have hclosed : IsClosedSubgroup j :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @IsClosedImmersion)
      (baseChange_map_isPullback (algebraBaseMap F K) j) hQ hK
  exact IsMaximalTorus.of_baseChange hclosed hmaxK

/-- Canonical projections are natural: if `j ≫ ψ = φ ≫ j'` for maximal tori `j : T → H`,
`j' : T' → H'`, a homomorphism of tori `φ : T → T'` and a homomorphism `ψ : H → H'`, then the
canonical projections intertwine `φ_*` on cocharacters with the induced map `π₁(H) → π₁(H')`. -/
theorem IsTorusProjection.map {H H' : GroupScheme (Spec (CommRingCat.of F))}
    {hH : IsConnectedReductive H} {hH' : IsConnectedReductive H'}
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ H} {j' : T'.toGrp ⟶ H'}
    (hj : IsMaximalTorus j) (hj' : IsMaximalTorus j') (φ : T ⟶ T') (ψ : H ⟶ H')
    (hcomm : j ≫ ψ = CommGroupScheme.groupHom φ ≫ j')
    {p : Ylat F K T →ₗ[ℤ] fundamentalGroup F H K hH}
    {p' : Ylat F K T' →ₗ[ℤ] fundamentalGroup F H' K hH'}
    (hp : IsTorusProjection hH j p) (hp' : IsTorusProjection hH' j' p') (ν : Ylat F K T) :
    p' (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ) =
      fundamentalGroupMap F K H H' hH hH' ψ (p ν) := by
  set aT := torusChoice hH j hj
  set aT' := torusChoice hH' j' hj'
  set bH := chosenChoice F H hH
  set bH' := chosenChoice F H' hH'
  obtain ⟨-, hind, -, -⟩ := algebraicFundamentalGroupMap F K H H' hH hH' aT aT' ψ
  have hcompat := (algebraicFundamentalGroupMap F K H H' hH hH' bH bH' ψ).2.2.2 aT aT'
  have hC := algebraicFundamentalGroupComparison F K H hH
  have hC' := algebraicFundamentalGroupComparison F K H' hH'
  have hfac : aT.IsTorusFactorization K aT' ψ
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ) := by
    show (GroupScheme.baseChange (algebraBaseMap F K)).map j ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map ψ =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map j'
    rw [← Functor.map_comp, hcomm, Functor.map_comp]
    rfl
  have hkey : aT.mapTo K aT' ψ (aT.projection K ν) =
      aT'.projection K (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ) := by
    rw [hind.2 aT' _ hfac ν, hC'.2.1 aT', LinearMap.id_apply]
  apply (hC'.1 bH' aT').2.2.1.injective
  rw [hp'.eq_comparison hj', hp.eq_comparison hj, ← LinearMap.comp_apply (bH'.comparison K aT'),
    hC'.2.2 aT' bH' aT', hC'.2.1 aT', LinearMap.id_apply]
  unfold fundamentalGroupMap
  rw [← LinearMap.comp_apply (bH'.comparison K aT'), hcompat, LinearMap.comp_apply,
    ← LinearMap.comp_apply (bH.comparison K aT), hC.2.2 aT bH aT, hC.2.1 aT, LinearMap.id_apply,
    hkey]

/-- The canonical projection from the cocharacters of the torus of a splitting `d` agrees with the
canonical projection of a maximal torus `j : T → H` through any isomorphism `eH : T̄_K ≅ T_K`
induced by conjugation in `H(K)` (`IsConjugatingIso`). -/
theorem IsPinnedProjection.eq_torusProjection [IsAffineHom H.X.hom]
    {hH : IsConnectedReductive H} {d : GaloisPinningData F K H}
    {p₀ : cocharacterLattice d.toSplitPinning.torus →ₗ[ℤ] fundamentalGroup F H K hH}
    (hp₀ : IsPinnedProjection d hH p₀) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : T.toGrp ⟶ H} (hj : IsMaximalTorus j) {h : affinePoints H (CommAlgCat.of F K)}
    {eH : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    (hconj : IsConjugatingIso d j h eH) {p : Ylat F K T →ₗ[ℤ] fundamentalGroup F H K hH}
    (hp : IsTorusProjection hH j p) (m : cocharacterLattice d.toSplitPinning.torus) :
    p₀ m = p (m ≫ eH.hom) := by
  obtain ⟨g, e, he, hp₀e⟩ := hp₀
  rw [hp₀e, hp.eq_comparison hj]
  set h' := (basePoints F K H).symm h
  have h1 := groupHom_inv_comp_eq_of_comp_eq eH _ _ h' hconj.groupHom_comp_baseChange_eq
  have hcc : (torusChoice hH j hj).IsConjugationComparison K (chosenChoice F H hH)
      (g * h'⁻¹) (eH.symm ≪≫ e) := by
    show (GroupScheme.baseChange (algebraBaseMap F K)).map j ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso (g * h'⁻¹)).hom =
      CommGroupScheme.groupHom (eH.inv ≫ e.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map (chosenChoice F H hH).inclusion
    rw [innerIso_mul_hom, ← Category.assoc, ← h1, groupHom_comp_groupHom, Category.assoc,
      Category.assoc, ← he]
    rfl
  have hcmp := ((algebraicFundamentalGroupComparison F K H hH).1 (torusChoice hH j hj)
    (chosenChoice F H hH)).2.2.2.2 _ _ hcc (m ≫ eH.hom)
  exact (hcmp.trans (congrArg _ (by simp))).symm

end Projection

section Refinement

variable [IsSepClosure F K]

/-- The refined endoscopic element on the torus of Kaletha's factor (5.1) restricts to the image
`s_T` of `s` in `T̂` (Kaletha 2016, §5.3; Langlands–Shelstad §3.2): let `j̄ : S̄ → H̄` and
`ṡ_S` be as in `IsTransportedRefinement`, `iH : T_H → H` a maximal torus and `f : T_H → S` an
isomorphism with `f ≫ q_S ≫ j̄ = iH ≫ q_H`. If the character `pinnedCenter p₀ (centerImage s)`
of the cocharacters of the torus of the splitting `dH` is `s_T` composed with the transport by
`f ∘ e_H` (`e_H` induced by conjugation in `H(K)`), then `ṡ_S(q_* λ) = s_T(λ)` for every
`λ ∈ X_*(S)`. -/
theorem IsTransportedRefinement.apply_mk_latticeMap {XH : ReductiveObject F}
    [IsAffineHom XH.G.X.hom] [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K}
    {s : ReductiveDualPlus hXH} {XS : TorusObject F} {jbar : XS.Sbar.toGrp ⟶ XH.Gbar}
    {sS : TorusDualPlus (K := K) XS} (hsS : IsTransportedRefinement hXH s XS jbar sS)
    {TH : CommGroupScheme (Spec (CommRingCat.of F))} {iH : TH.toGrp ⟶ XH.G}
    (hiH : IsMaximalTorus iH) {f : TH ⟶ XS.S} [IsIso f]
    (hcomm : CommGroupScheme.groupHom (f ≫ XS.q) ≫ jbar = iH ≫ XH.q)
    {dH : GaloisPinningData F K XH.G}
    {p₀ : cocharacterLattice dH.toSplitPinning.torus →ₗ[ℤ]
      fundamentalGroup F XH.G K hXH.reductive}
    (hp₀ : IsPinnedProjection dH hXH.reductive p₀) {hH : affinePoints XH.G (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    (hconj : IsConjugatingIso dH iH hH eH)
    {sT : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj XS.S)) →* ℂˣ}
    (hsT : pinnedCenter p₀ (centerImage s) =
      sT.comp (cocharacterTransport dH eH f).toMultiplicative)
    (lam : Ylat F K XS.S) :
    sS (Multiplicative.ofAdd (YbarPlus.mk (K := K) XS.q (latticeMap XS.q lam))) =
      sT (Multiplicative.ofAdd lam) := by
  obtain ⟨pbar, hpbar, hsSp⟩ := hsS
  obtain ⟨pH, hpH⟩ := exists_isTorusProjection (K := K) hXH.reductive iH hiH
  have hjbar := hpbar.isMaximalTorus
  set fK := (CommGroupScheme.baseChange (algebraBaseMap F K)).map f
  set m : cocharacterLattice dH.toSplitPinning.torus := lam ≫ inv fK ≫ eH.inv
  have hm : (m ≫ eH.hom) ≫ fK = lam := by simp [m]
  have h1 : sT (Multiplicative.ofAdd lam) =
      pinnedCenter p₀ (centerImage s) (Multiplicative.ofAdd m) := by
    rw [hsT]
    change _ = sT (Multiplicative.ofAdd (m ≫ eH.hom ≫ fK))
    rw [← Category.assoc, hm]
  rw [h1]
  change _ = centerImage s (Multiplicative.ofAdd (p₀ m))
  rw [hp₀.eq_torusProjection hiH hconj hpH m]
  change _ = s (Multiplicative.ofAdd ((augmentationImageRed hXH).mkQ
    (fundamentalGroupMap F K XH.G XH.Gbar hXH.reductive hXH.reductive_bar XH.q
      (pH (m ≫ eH.hom)))))
  rw [← hpH.map hiH hjbar (f ≫ XS.q) XH.q hcomm.symm hpbar (m ≫ eH.hom), ← hsSp]
  congr 3
  change lam ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map XS.q = _
  rw [Functor.map_comp, ← Category.assoc, hm]

end Refinement

end Langlands.Endoscopy.Rigid
