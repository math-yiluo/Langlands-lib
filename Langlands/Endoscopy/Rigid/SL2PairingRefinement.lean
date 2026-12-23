import Langlands.Endoscopy.Rigid.SL2PairingLattice
import Langlands.Endoscopy.Rigid.SL2FactorStatement
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.Geometry.Building.Kottwitz.TorusTargetFundamentalMap
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof

/-! # The refined endoscopic element on the norm-one torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

section Inner

variable {S : Scheme.{u}}

/-- Images of points of a commutative group scheme commute. -/
theorem commute_comp_of_isCommMonObj {H G : GroupScheme S} [IsCommMonObj H.X] (f : H ⟶ G)
    (U : Over S) (x y : U ⟶ H.X) : Commute (x ≫ f.hom.hom) (y ≫ f.hom.hom) := by
  change (x ≫ f.hom.hom) * (y ≫ f.hom.hom) = (y ≫ f.hom.hom) * (x ≫ f.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Conjugation by the image of a point of a commutative group scheme is trivial on the image. -/
theorem baseChange_comp_innerIso_hom {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsCommMonObj H.X] (f : H ⟶ G)
    (h : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj H)) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map f ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map f) h)).hom =
      (GroupScheme.baseChange (algebraBaseMap F K)).map f := by
  apply Weighted.comp_innerIso_hom_eq_self
  intro U y
  exact Weighted.commute_baseChange_map (algebraBaseMap F K) f f
    (commute_comp_of_isCommMonObj f) U (constantPoint _ h U) y

/-- A homomorphism surjective on `K`-points is surjective on the rational points of its base
change to `K`. -/
theorem rationalPoints_map_baseChange_surjective {H G : GroupScheme (Spec (CommRingCat.of F))}
    (f : H ⟶ G) (hf : Function.Surjective (H.affinePointsTarget f (CommAlgCat.of F K))) :
    Function.Surjective
      (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map f)) := by
  intro y
  obtain ⟨x, hx⟩ := hf (GaloisPointComparison.baseChangeCoeffEquiv F K G y)
  refine ⟨(GaloisPointComparison.baseChangeCoeffEquiv F K H).symm x, ?_⟩
  apply (GaloisPointComparison.baseChangeCoeffEquiv F K G).injective
  rw [GaloisPointComparison.baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply, hx]

/-- For `f : H → G` surjective on `K`-points with `H` commutative, conjugation by any `g ∈ G(K)`
is trivial on the image of `f`. -/
theorem baseChange_comp_innerIso_hom_of_surjective {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsCommMonObj H.X] (f : H ⟶ G)
    (hf : Function.Surjective (H.affinePointsTarget f (CommAlgCat.of F K)))
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map f ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom =
      (GroupScheme.baseChange (algebraBaseMap F K)).map f := by
  obtain ⟨h, rfl⟩ := rationalPoints_map_baseChange_surjective f hf g
  exact baseChange_comp_innerIso_hom f h

end Inner

section Refinement

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- The homomorphism `a.torus → T_H` given by a maximal torus `a.torus → H` of an endoscopic
group `H` which is itself a torus, through the isomorphism `iH : T_H → H`. -/
def torusToMaximal {H : GroupScheme (Spec (CommRingCat.of F))} {T TH : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ H) (iH : TH.toGrp ⟶ H) [IsIso iH] : T ⟶ TH :=
  Additive.ofMul (i ≫ inv iH)

/-- Computation of `π₁(q) : π₁(H) → π₁(H̄)` on a presentation of `π₁(H)`, when the maximal torus
`iH : T_H → H` is an isomorphism and `q ∘ iH` factors as `j̄ ∘ q_S ∘ f`: on the image of a
cocharacter `ν` of the torus of the presentation, it is the projection `p` of `j̄` applied to the
cocharacter `q_S ∘ f ∘ iH⁻¹ ∘ ν` of `S̄`. -/
theorem mapTo_projection_eq {XH : ReductiveObject F} (hXH : XH.IsValid K)
    {XS : TorusObject F} {TH : CommGroupScheme (Spec (CommRingCat.of F))}
    (iH : TH.toGrp ⟶ XH.G) [IsIso iH] (f : TH ⟶ XS.S) (jbar : XS.Sbar.toGrp ⟶ XH.Gbar)
    (hjbar : CommGroupScheme.groupHom (f ≫ XS.q) ≫ jbar = iH ≫ XH.q)
    (p : Ylat F K XS.Sbar →ₗ[ℤ] fundamentalGroup F XH.Gbar K hXH.reductive_bar)
    (hp : IsTorusProjection hXH.reductive_bar jbar p) (a : Choice F XH.G) (ν : a.lattice K) :
    a.mapTo K (chosenChoice F XH.Gbar hXH.reductive_bar) XH.q (a.projection K ν) =
      p (latticeMap XS.q (latticeMap (torusToMaximal a.inclusion iH ≫ f) ν)) := by
  obtain ⟨g, e', hg, hpe⟩ := hp
  have hsurj : Function.Surjective
      (affinePointsTarget TH.toGrp (iH ≫ XH.q) (CommAlgCat.of F K)) := by
    intro y
    obtain ⟨x, rfl⟩ := hXH.surjective y
    refine ⟨XH.G.affinePointsTarget (inv iH) (CommAlgCat.of F K) x, ?_⟩
    change (x ≫ (inv iH).hom.hom) ≫ (iH ≫ XH.q).hom.hom = x ≫ XH.q.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc, ← Category.assoc (inv iH).hom.hom,
      ← Grp.comp_hom_hom, IsIso.inv_hom_id, Grp.id_hom_hom, Category.id_comp]
  have hfac : a.IsTorusFactorization K (chosenChoice F XH.Gbar hXH.reductive_bar) XH.q
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (torusToMaximal a.inclusion iH ≫ f ≫ XS.q) ≫ e'.hom) := by
    unfold Choice.IsTorusFactorization
    have key : (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map XH.q =
        CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
            (torusToMaximal a.inclusion iH)) ≫
          CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
            (f ≫ XS.q)) ≫ CommGroupScheme.groupHom e'.hom ≫
              (GroupScheme.baseChange (algebraBaseMap F K)).map
                (chosenChoice F XH.Gbar hXH.reductive_bar).inclusion := by
      calc (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
            (GroupScheme.baseChange (algebraBaseMap F K)).map XH.q =
          CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
              (torusToMaximal a.inclusion iH)) ≫
            (GroupScheme.baseChange (algebraBaseMap F K)).map (iH ≫ XH.q) := by
            change _ = (GroupScheme.baseChange (algebraBaseMap F K)).map (a.inclusion ≫ inv iH) ≫
              (GroupScheme.baseChange (algebraBaseMap F K)).map (iH ≫ XH.q)
            rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
        _ = CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
              (torusToMaximal a.inclusion iH)) ≫
            (GroupScheme.baseChange (algebraBaseMap F K)).map (iH ≫ XH.q) ≫
              (((GroupScheme.baseChange (algebraBaseMap F K)).obj XH.Gbar).innerIso g).hom := by
            rw [baseChange_comp_innerIso_hom_of_surjective (iH ≫ XH.q) hsurj g]
        _ = CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
              (torusToMaximal a.inclusion iH)) ≫
            CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
              (f ≫ XS.q)) ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map jbar ≫
              (((GroupScheme.baseChange (algebraBaseMap F K)).obj XH.Gbar).innerIso g).hom := by
            rw [← hjbar, Functor.map_comp, Category.assoc]
            rfl
        _ = _ := by rw [hg]
    rw [key, Functor.map_comp (CommGroupScheme.baseChange (algebraBaseMap F K))
      (torusToMaximal a.inclusion iH) (f ≫ XS.q)]
    change _ = ((CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
            (torusToMaximal a.inclusion iH)) ≫
          CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
            (f ≫ XS.q))) ≫ CommGroupScheme.groupHom e'.hom) ≫
              (GroupScheme.baseChange (algebraBaseMap F K)).map
                (chosenChoice F XH.Gbar hXH.reductive_bar).inclusion
    simp only [Category.assoc]
  have hind := (algebraicFundamentalGroupMap F K XH.G XH.Gbar hXH.reductive
    hXH.reductive_bar a (chosenChoice F XH.Gbar hXH.reductive_bar) XH.q).2.1
  have hν := hind.2 _ _ hfac ν
  rw [(algebraicFundamentalGroupComparison F K XH.Gbar hXH.reductive_bar).2.1, LinearMap.id_apply]
    at hν
  rw [hν, hpe, ← latticeMap_comp]
  congr 1

/-- If `ṡ_S` is trivial on the image of `X_*(S)` in `Ȳ_+`, then the image of `ṡ` in `Z(Ĥ)` is
trivial: every element of `π₁(H)` is the image of a cocharacter of the torus `H` itself. -/
theorem centerImage_eq_one_of_forall {XH : ReductiveObject F} [IsAffineHom XH.Gbar.X.hom]
    (hXH : XH.IsValid K) (s : ReductiveDualPlus hXH) {XS : TorusObject F}
    {TH : CommGroupScheme (Spec (CommRingCat.of F))} (iH : TH.toGrp ⟶ XH.G) [IsIso iH]
    (f : TH ⟶ XS.S) (jbar : XS.Sbar.toGrp ⟶ XH.Gbar) (sS : TorusDualPlus (K := K) XS)
    (hjbar : CommGroupScheme.groupHom (f ≫ XS.q) ≫ jbar = iH ≫ XH.q)
    (hs : IsTransportedRefinement hXH s XS jbar sS)
    (h1 : ∀ y : Ylat F K XS.S,
      sS (Multiplicative.ofAdd (YbarPlus.mk XS.q (latticeMap XS.q y))) = 1) :
    centerImage s = 1 := by
  obtain ⟨p, hp, hsp⟩ := hs
  refine MonoidHom.ext fun m => ?_
  rw [MonoidHom.one_apply]
  obtain ⟨ν, hν⟩ := Submodule.mkQ_surjective _ (Multiplicative.toAdd m)
  change s (Multiplicative.ofAdd ((augmentationImageRed hXH).mkQ
    (fundamentalGroupMap F K XH.G XH.Gbar hXH.reductive hXH.reductive_bar XH.q
      (Multiplicative.toAdd m)))) = 1
  rw [← hν]
  change s (Multiplicative.ofAdd ((augmentationImageRed hXH).mkQ
    ((chosenChoice F XH.G hXH.reductive).mapTo K (chosenChoice F XH.Gbar hXH.reductive_bar) XH.q
      ((chosenChoice F XH.G hXH.reductive).projection K ν)))) = 1
  rw [mapTo_projection_eq hXH iH f jbar hjbar p hp, ← hsp, h1]

/-- Under the hypotheses of `centerImage_eq_one_of_forall`, if the image of `ṡ` in `Z(Ĥ)` is
nontrivial, then `ṡ_S` is nontrivial on the image of some cocharacter of `S` in `Ȳ_+`. -/
theorem exists_sS_latticeMap_ne_one {XH : ReductiveObject F} [IsAffineHom XH.Gbar.X.hom]
    (hXH : XH.IsValid K) (s : ReductiveDualPlus hXH) {XS : TorusObject F}
    {TH : CommGroupScheme (Spec (CommRingCat.of F))} (iH : TH.toGrp ⟶ XH.G) [IsIso iH]
    (f : TH ⟶ XS.S) (jbar : XS.Sbar.toGrp ⟶ XH.Gbar) (sS : TorusDualPlus (K := K) XS)
    (hjbar : CommGroupScheme.groupHom (f ≫ XS.q) ≫ jbar = iH ≫ XH.q)
    (hs : IsTransportedRefinement hXH s XS jbar sS) (hne : centerImage s ≠ 1) :
    ∃ y : Ylat F K XS.S, sS (Multiplicative.ofAdd (YbarPlus.mk XS.q (latticeMap XS.q y))) ≠ 1 := by
  by_contra h
  exact hne (centerImage_eq_one_of_forall hXH s iH f jbar sS hjbar hs
    fun y => not_not.1 fun hy => h ⟨y, hy⟩)

omit [IsSepClosure F K] in
/-- If some `σ` acts by `-1` on `X_*(S)`, then `q_S(2y) ∈ I X_*(S)` for every cocharacter `y`. -/
theorem latticeMap_two_smul_mem_augmentationImage {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) (σ : K ≃ₐ[F] K) (hσ : ∀ y, LocalDuality.torusAction F K S σ y = -y)
    (y : Ylat F K S) : latticeMap q ((2 : ℤ) • y) ∈ augmentationImage (K := K) q := by
  have hmem : LocalDuality.torusAction F K Sbar σ (latticeMap q y) - latticeMap q y ∈
      augmentationImage (K := K) q := Submodule.subset_span ⟨σ, y, rfl⟩
  rw [← latticeMap_torusAction, hσ, map_neg] at hmem
  have h2 : latticeMap q ((2 : ℤ) • y) = -(-latticeMap q y - latticeMap q y) := by
    rw [map_zsmul, two_zsmul]; abel
  rw [h2]
  exact neg_mem hmem

omit [IsSepClosure F K] in
/-- **The value of `ṡ_S` on the image of `X_*(S)`.** Let `σ` act by `-1` on `X_*(S) ≅ ℤ` (through
`coord`). If `ṡ_S` is nontrivial on the image of `X_*(S)` in `Ȳ_+ = X_*(S̄)/I X_*(S)`, then it
takes the value `(-1)^{coord y}` on the image of `y`. -/
theorem sS_latticeMap_eq_neg_one_zpow {XS : TorusObject F} (sS : TorusDualPlus (K := K) XS)
    (σ : K ≃ₐ[F] K) (hσ : ∀ y, LocalDuality.torusAction F K XS.S σ y = -y)
    (coord : Ylat F K XS.S ≃+ ℤ)
    (hex : ∃ y : Ylat F K XS.S, sS (Multiplicative.ofAdd (YbarPlus.mk XS.q (latticeMap XS.q y))) ≠ 1)
    (y : Ylat F K XS.S) :
    sS (Multiplicative.ofAdd (YbarPlus.mk XS.q (latticeMap XS.q y))) = (-1 : ℂˣ) ^ coord y := by
  let G : Multiplicative (Ylat F K XS.S) →* ℂˣ :=
    sS.comp (AddMonoidHom.toMultiplicative
      ((augmentationImage (K := K) XS.q).mkQ.toAddMonoidHom.comp
        (latticeMap (K := K) XS.q).toAddMonoidHom))
  have hG : ∀ y, sS (Multiplicative.ofAdd (YbarPlus.mk XS.q (latticeMap XS.q y))) =
      G (Multiplicative.ofAdd y) := fun _ => rfl
  have hpow : ∀ y, G (Multiplicative.ofAdd y) = G (Multiplicative.ofAdd (coord.symm 1)) ^ coord y := by
    intro y
    conv_lhs => rw [← coord.symm_apply_apply y]
    have : coord.symm (coord y) = coord y • coord.symm 1 := by
      have h := map_zsmul coord.symm.toAddMonoidHom (coord y) 1
      rw [smul_eq_mul, mul_one] at h
      exact h
    rw [this, ofAdd_zsmul, map_zpow]
  have hsq : G (Multiplicative.ofAdd (coord.symm 1)) ^ 2 = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, ← natCast_zsmul, ← hG]
    have : YbarPlus.mk XS.q (latticeMap XS.q (((2 : ℕ) : ℤ) • coord.symm 1)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (latticeMap_two_smul_mem_augmentationImage XS.q σ hσ _)
    rw [this, ofAdd_zero, map_one]
  have hval : G (Multiplicative.ofAdd (coord.symm 1)) = -1 := by
    rcases mul_self_eq_one_iff.1 (show
        ((G (Multiplicative.ofAdd (coord.symm 1)) : ℂ) * G (Multiplicative.ofAdd (coord.symm 1))) = 1
        by rw [← Units.val_mul, ← sq, hsq, Units.val_one]) with h | h
    · exfalso
      obtain ⟨z, hz⟩ := hex
      apply hz
      rw [hG, hpow, Units.val_eq_one.1 h, one_zpow]
    · exact Units.ext (by rw [h, Units.val_neg, Units.val_one])
  rw [hG, hpow, hval]

end Refinement

section Datum

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {WF : Type u} [Group WF] [TopologicalSpace WF] {L : Generic.MatrixLGroup WF}

/-- For a refined endoscopic datum `(H, 𝓗, ṡ, η)` refining a standard endoscopic datum whose
element `s` is nontrivial, the image of `ṡ` in `Z(Ĥ)` is nontrivial. -/
theorem IsRefinedEndoscopicDatum.centerImage_ne_one {D : Data.StandardEndoscopicDatum L}
    {q : WF →* (K ≃ₐ[F] K)} {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom]
    [LocallyOfFiniteType XG.G.X.hom] {dG : GaloisPinningData F K XG.G}
    {jG : PinnedDualTorus dG →* ComplexGL L.n} {xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
    {jH : PinnedDualTorus dH →* ComplexGL L.n} {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {ζ : XG.Z ≅ XH.Z} {s : ReductiveDualPlus hXH}
    (hD : IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s) (hs : D.s ≠ 1) :
    centerImage s ≠ 1 := by
  intro h
  obtain ⟨p, -, hp⟩ := hD.image
  rw [h] at hp
  apply hs
  rw [← hp]
  have : pinnedCenter p (1 : ReductiveCenterDual hXH) = 1 := MonoidHom.one_comp _
  rw [this, map_one]

/-- The element `s` of the elliptic endoscopic datum of `SL₂` attached to a quadratic extension
is nontrivial. -/
theorem quadraticDatum_s_ne_one {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F K] [IsTopologicalGroup WF] (τ : E →ₐ[F] K) (q : WF →ₜ* (K ≃ₐ[F] K))
    (hq : DenseRange q) (h₂ : Module.finrank F E = 2) :
    (SL2EllipticTorus.quadraticDatum τ q hq h₂).s ≠ 1 := by
  change SL2EllipticTorus.sElt ≠ 1
  intro h
  have h00 := congrArg (fun g : ComplexGL 3 => g.val 0 0) h
  simp only [SL2EllipticTorus.sElt_val, Units.val_one] at h00
  norm_num at h00

end Datum

end Langlands.Endoscopy.Rigid
