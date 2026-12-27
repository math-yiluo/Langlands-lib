import Langlands.Endoscopy.Rigid.InnerTwistTorusCocycle
import Langlands.Endoscopy.Rigid.CommonObjectTateNakayama
import Langlands.Endoscopy.Rigid.CommonObjectPairing
import Langlands.Endoscopy.Rigid.ChoiceCommonObject
import Langlands.Endoscopy.Rigid.InvariantQuotientDescent
import Langlands.Endoscopy.Rigid.StableConjugateFactor
import Langlands.Endoscopy.Rigid.StronglyRegularTerms
import Langlands.Endoscopy.Rigid.WeilTransferStatement
import Langlands.Endoscopy.TransferFactor.AdmissibleEmbeddingTransport
import Langlands.Endoscopy.TransferFactor.QuasiSplitPartNonzero

/-! # Kaletha's factor (5.1) is an absolute transfer factor for the inner form -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

section Side

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
  {W : UExtension F K} {iotaT : TorusFamily W}
  {hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i)}
  {WF : Type u} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}
  {D : StandardEndoscopicDatum L} {q : WF →* (K ≃ₐ[F] K)}
  {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
  {hXG : XG.IsValid K} {dG : GaloisPinningData F K XG.G}
  {jG : PinnedDualTorus dG →* ComplexGL L.n}
  {xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
  {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
  [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
  {jH : PinnedDualTorus dH →* ComplexGL L.n}
  {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {ζ : XG.Z ≅ XH.Z} {s : ReductiveDualPlus hXH}
  {a₀ : AlgebraicFundamentalGroup.Choice F XG.G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {pair : TorusPairingFamily F K WF} {art : Subgroup WF → WF → Kˣ}
  {s₀ sH : WF → ComplexGL L.n} {v : AbsoluteValue F ℝ}

/-- **One value of (5.1) on the torus of an admissible choice.** Let `Δ = ε Δ_0` be Whittaker
normalized, `t = (ψ, z)` a rigid inner twist with `u` realizing `ψ⁻¹`, and `(a, b)` the terms of
(5.1) at `(γ, δ')` (`IsRigidFactorTerms`, through a maximal torus `S` of an object `X_S` of `𝒯`).
Let `c` be admissible at `(γ, c.imageInG)` and `h ∈ G_sc(K)` satisfy
`π(h) ψ⁻¹(δ') π(h)⁻¹ = c.imageInG` in `G(K)` and `x(σ) = h u(σ) σ(h)⁻¹ ∈ T_sc(K)`.
Then `a = ε Δ_qs(c) d` with
`Δ_qs(c) ≠ 0` and `d⁻¹` the Tate–Nakayama value of a class `[A]`, `A(σ) = k σ(k)⁻¹`, at the
restriction of `s_T`; there is an isomorphism `φ : T ≅ S` over `F` with `i_S ∘ φ = Int(π(k)⁻¹) ∘ i`
compatible with the embeddings and with `ṡ_S(q_* λ) = s_T(φ⁻¹ λ)`; and `b = ⟨[C], ṡ_S⟩` for a
rigid cocycle `C(w) = φ(τ⁻¹ σ_w(τ) x(σ_w) A(σ_w)⁻¹) Y(w)` with `i_S(Y(w)) = π(u(σ_w))⁻¹ z(w)`. -/
theorem IsRigidFactorTerms.exists_choiceCocycle [CharZero F]
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hD : IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s)
    {ε : ℂ} {Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ}
    (hΔ : IsWhittakerNormalized D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ε Δ)
    (t : RigidInnerTwist W XG.G XG.z)
    {u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
    (hu : IsInnerTwistCochain F K a₀ (isoPoints t.iso).symm u)
    {gH : affinePoints XH.G (CommAlgCat.of F F)} {δ' : t.target.affinePoints (CommAlgCat.of F F)}
    {a : ℂ} {b : ℂˣ}
    (hterms : IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b)
    {c : QuasiSplitChoice F K L.untwisted XG.G XH.G}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH gH c.imageInG c)
    {h : affinePoints a₀.cover (CommAlgCat.of F K)}
    (hh : coverPoints F K a₀ h * (isoPoints t.iso).symm (GaloisPoint.extend F K t.target δ') *
        (coverPoints F K a₀ h)⁻¹ =
      affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K)
        (GaloisPoint.extend F K c.torus.toGrp c.image))
    {x : (K ≃ₐ[F] K) →
      affinePoints (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus.toGrp (CommAlgCat.of F K)}
    (hx : ∀ σ, scTorusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) (x σ) =
      h * u σ * (σ • h)⁻¹) :
    ∃ (XS : TorusObject F) (hXS : XS.IsValid K) (ζS : XS.Z ≅ XG.Z) (iS : XS.S.toGrp ⟶ XG.G)
      (φ : c.torus ≅ XS.S) (k : affinePoints a₀.cover (CommAlgCat.of F K))
      (jbar : XS.Sbar.toGrp ⟶ XH.Gbar) (sS : TorusDualPlus (K := K) XS)
      (A : Cocycle (K ≃ₐ[F] K) (affinePoints
        (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus.toGrp (CommAlgCat.of F K)))
      (hA : IsLocallyConstant A.val)
      (κA : fixedDual (torusAction F K (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus))
      (C : RigidCocycle W (affinePoints XS.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K XS.z))
      (τ : affinePoints c.torus.toGrp (CommAlgCat.of F K))
      (Y : W.carrier → affinePoints XS.S.toGrp (CommAlgCat.of F K)) (d : ℂˣ),
      a = ε * deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c * d ∧
      deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c ≠ 0 ∧
      κA.val = scRestriction F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.sT ∧
      HasTorusValue F K _ κA (lcClass A hA) d⁻¹ ∧
      b = torusPairing iotaT XS hXS (RigidH1.mk W C) sS ∧
      XS.z ≫ iS = ζS.hom ≫ XG.z ∧
      Function.Injective (affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K)) ∧
      IsIso c.embedding ∧
      (∀ τ' : affinePoints c.torus.toGrp (CommAlgCat.of F K),
        affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K)
            (affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom)
              (CommAlgCat.of F K) τ') =
          (coverPoints F K a₀ k)⁻¹ *
            affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K) τ' *
            coverPoints F K a₀ k) ∧
      CommGroupScheme.groupHom (c.embedding ≫ φ.hom ≫ XS.q) ≫ jbar = c.inclusionH ≫ XH.q ∧
      IsTransportedRefinement hXH s XS jbar sS ∧
      (∀ lam : Ylat F K XS.S,
        sS (Multiplicative.ofAdd (YbarPlus.mk (K := K) XS.q (latticeMap XS.q lam))) =
          c.sT (Multiplicative.ofAdd
            (lam ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv))) ∧
      (∀ w, affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) (Y w) =
        (coverPoints F K a₀ (u (W.proj w)))⁻¹ * t.cocycle.val.val w) ∧
      ∀ w, C.val.val w =
        affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
          (τ⁻¹ * W.proj w • τ *
            affinePointsTarget _ (CommGroupScheme.groupHom
              (choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus)
              (CommAlgCat.of F K) (x (W.proj w)) *
            (affinePointsTarget _ (CommGroupScheme.groupHom
              (choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus)
              (CommAlgCat.of F K) (A.val (W.proj w)))⁻¹) * Y w := by
  have : Smooth XG.G.X.hom := hXG.reductive.smooth
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, cl, jbar, sS,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hsS, ha, hb⟩ := hterms
  -- the centralizer of `δ` in `G(K)` is `i_S(S(K))`
  have hcentS : ∀ g : affinePoints XG.G (CommAlgCat.of F K), g * δK.val = δK.val * g ↔
      g ∈ (affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K)).range := by
    intro g
    rw [MonoidHom.mem_range]
    constructor
    · intro hg
      obtain ⟨y, hy⟩ := h₁₀.2 ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr hg⟩
      exact ⟨y, by rw [← h₁₁ y, hy]⟩
    · rintro ⟨y, rfl⟩
      rw [← h₁₁ y]
      exact Subgroup.mem_centralizer_singleton_iff.mp (κ y).2
  have hreg : IsStronglyRegularPoint F K δ := isStronglyRegularPoint_of_centralizer h₁ h₃ h₁₀ h₁₁
  -- `π(h) g` conjugates `δ` to `c.imageInG`
  have hpt : (isoPoints t.iso).symm d.point = d.conj * δK.val * d.conj⁻¹ := by
    rw [← d.conj_eq, MulEquiv.symm_apply_apply]
  have hx₀ : (coverPoints F K a₀ h * d.conj) * δK.val * (coverPoints F K a₀ h * d.conj)⁻¹ =
      GaloisPoint.extend F K XG.G c.imageInG := by
    have h₂' : d.point = GaloisPoint.extend F K t.target δ' := h₂
    rw [extend_imageInG a₀ c, ← hh, ← h₂', hpt]
    group
  have hcent := centralizerLeTorus_of_conj a₀ c iS h₃ _ _ hcentS hx₀
  have hx₁ : (coverPoints F K a₀ h * d.conj) * GaloisPoint.extend F K XG.G δ *
      (coverPoints F K a₀ h * d.conj)⁻¹ = GaloisPoint.extend F K XG.G c.imageInG := by
    rw [← hx₀, h₁]
    rfl
  have hc₀ := IsQuasiSplitChoice.of_conj D q a₀ dsc dG dH ℓ pair art jH s₀ sH hc hcent _ hx₁
  -- `Δ_III₁(γ, δ)` and its witnesses
  have hd := isDeltaIIIOneValue_deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) δ
    c.image c.sT hc₀.deltaIIIOne
  obtain ⟨_, κA, ⟨A, hA, ⟨k, hk, hAk⟩, rfl⟩, hκA, hTV⟩ := hd
  have hk' : coverPoints F K a₀ k * δK.val * (coverPoints F K a₀ k)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
        (GaloisPoint.extend F K c.torus.toGrp c.image) := by
    rw [h₁]
    exact hk
  -- the transport `φ : T ≅ S` of the admissible embedding
  have hδS : affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH =
      affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH := rfl
  have hcS : CentralizerLeImage F K iS (affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F F)
      (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH)) := by
    intro g hg
    rw [h₉] at hg
    refine (hcentS g).1 ?_
    rw [h₁]
    exact hg
  have hy : coverPoints F K a₀ k * GaloisPoint.extend F K XG.G
        (affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F F)
          (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH)) *
        (coverPoints F K a₀ k)⁻¹ =
      affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K)
        (GaloisPoint.extend F K c.torus.toGrp c.image) := by
    rw [h₉]
    exact hk
  obtain ⟨φ, ψH, hH, eH, hemb, hψH, hconj, hsdual, hφ⟩ :=
    exists_dualTorus_transport_of_isAdmissibleEmbedding D q a₀ dsc dG dH ℓ pair art jH s₀ sH
      hdata hreg hc₀ h₃ h₄ h₆ h₈ hδS hcS hy
  have hs := fun lam => IsTransportedRefinement.apply_mk_latticeMap_of_dualTorus hD hsS h₄ h₁₃
    hconj hsdual lam
  have hj := groupHom_comp_quotient_of_torusIso c.embedding φ ψH f XS.q jbar c.inclusionH iH
    XH.q hemb hψH h₁₃
  have hiso : IsIso c.embedding := by
    have e : c.embedding = ψH.hom ≫ f ≫ φ.inv := by
      rw [← Category.assoc, ← hemb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    infer_instance
  -- the rigid cocycle on `S`
  have hh' : coverPoints F K a₀ h * (isoPoints t.iso).symm d.point * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
        (GaloisPoint.extend F K c.torus.toGrp c.image) := by
    rw [h₂]
    exact hh
  obtain ⟨C, τ, Y, hC, hY, hCw⟩ := exists_rigidCocycle_eq_torusPoints hXG.central hsurj a₀ t hu
    d h₁₀ h₁₁ h₁₂ c.inclusion c.isMaximal hcent h hh' x hx k hk' A.val hAk φ hφ
  refine ⟨XS, hXS, ζS, iS, φ, k, jbar, sS, A, hA, κA, C, τ, Y,
    deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) δ c.image c.sT,
    ?_, deltaQuasiSplitPart_ne_zero D q a₀ dsc dG dH ℓ pair art jH s₀ sH v hdata hreg hc₀,
    hκA, hTV, by rw [hb, hC], h₇, ?_, hiso, hφ, hj, hsS, hs, hY, hCw⟩
  · rw [ha, hΔ gH δ c hreg hc₀, deltaZero, deltaQuasiSplitPart]
    ring
  · intro y₁ y₂ e
    apply h₁₀.1
    apply Subtype.ext
    rw [h₁₁, h₁₁, e]

end Side

/-- An identity in a commutative group, used for the cocycle condition of a product of cocycles. -/
theorem cocycle_identity {M : Type*} [CommGroup M] (a b c d e f : M) :
    a * b * (c * d) * (e * f)⁻¹ = a * c * e⁻¹ * (b * d * f⁻¹) := by
  rw [mul_inv]
  ac_rfl

section Central

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]

/-- The image in `G(K)` of a central element `z = x ∈ T_sc(K)` of `G_sc(K)` is central: every
`g ∈ G(K)` is `π(h) t` with `t ∈ T(K)`, `π(z) = i(x)` lies in the commutative group `T(K)`, and
`z` commutes with `h`. -/
theorem coverPoints_scTorusPoints_mem_center [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (a₀ : AlgebraicFundamentalGroup.Choice F G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (y : affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K))
    (hy : scTorusPoints F K (choiceWithTorus a₀ i hi) y ∈
      Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K))) :
    coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) ∈
      Subgroup.center (affinePoints G (CommAlgCat.of F K)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨h, τ, rfl⟩ := exists_coverPoints_mul_torusPoints (K := K) (choiceWithTorus a₀ i hi) g
  have e₁ := Subgroup.mem_center_iff.mp hy h
  have e₀ := torusPoints_scToTorus (K := K) (choiceWithTorus a₀ i hi) y
  have e₂ : torusPoints F K (choiceWithTorus a₀ i hi) τ *
        coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) =
      coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) *
        torusPoints F K (choiceWithTorus a₀ i hi) τ := by
    change _ * coverPoints F K (choiceWithTorus a₀ i hi) _ =
      coverPoints F K (choiceWithTorus a₀ i hi) _ * _
    rw [← e₀, ← map_mul, ← map_mul]
    congr 1
    let : CommGroup (affinePoints T.toGrp (CommAlgCat.of F K)) := Hom.commGroup
    exact mul_comm _ _
  change coverPoints F K a₀ h * torusPoints F K (choiceWithTorus a₀ i hi) τ * _ =
    _ * (coverPoints F K a₀ h * torusPoints F K (choiceWithTorus a₀ i hi) τ)
  calc coverPoints F K a₀ h * torusPoints F K (choiceWithTorus a₀ i hi) τ *
        coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) =
      coverPoints F K a₀ h * (coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) *
        torusPoints F K (choiceWithTorus a₀ i hi) τ) := by rw [mul_assoc, e₂]
    _ = coverPoints F K a₀ (h * scTorusPoints F K (choiceWithTorus a₀ i hi) y) *
        torusPoints F K (choiceWithTorus a₀ i hi) τ := by rw [map_mul, mul_assoc]
    _ = coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y * h) *
        torusPoints F K (choiceWithTorus a₀ i hi) τ := by rw [e₁]
    _ = _ := by rw [map_mul, mul_assoc]

/-- For `i_S ∘ φ = Int(y⁻¹) ∘ i` and `x ∈ T_sc(K)` central in `G_sc(K)`, `i_S(φ(x))` is the
central element `π(x)` of `G(K)`. -/
theorem iS_phi_scToTorus_eq [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (a₀ : AlgebraicFundamentalGroup.Choice F G)
    {T S : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (iS : S.toGrp ⟶ G) (φ : T ≅ S) (g : affinePoints G (CommAlgCat.of F K))
    (hφ : ∀ τ : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget S.toGrp iS (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) τ) =
        g⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) τ * g)
    (y : affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K))
    (hy : scTorusPoints F K (choiceWithTorus a₀ i hi) y ∈
      Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K))) :
    affinePointsTarget S.toGrp iS (CommAlgCat.of F K)
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
          (affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus)
            (CommAlgCat.of F K) y)) =
      coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) := by
  have hc := coverPoints_scTorusPoints_mem_center a₀ i hi y hy
  rw [hφ]
  have e₀ := torusPoints_scToTorus (K := K) (choiceWithTorus a₀ i hi) y
  change g⁻¹ * torusPoints F K (choiceWithTorus a₀ i hi) _ * g = _
  rw [e₀]
  change g⁻¹ * coverPoints F K a₀ _ * g = _
  rw [Subgroup.mem_center_iff.mp hc g⁻¹, mul_assoc, inv_mul_cancel, mul_one]

end Central

section Main

/-- **Kaletha 2016, Proposition 5.6 (second assertion), for a Whittaker normalized factor.**
Assume the refined datum and Weil transfer data. Let `Δ = ε Δ_0` be Whittaker normalized
(`IsWhittakerNormalized`). For values `v₁`, `v₂` of (5.1) at `(γ₁, δ'₁)`, `(γ₂, δ'₂)` and a value
`r` of the relative factor `Δ(γ₁, δ'₁; γ₂, δ'₂)` for the inner form, `v₁ = v₂ r`. -/
theorem rigidFactorTransfer_of_isWhittakerNormalized
    (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (hinv : ∀ y, inv y = Langlands.GaloisCohomology.Local.invariant F K y)
    (W : UExtension F K) (_hW : W.IsCanonical inv)
    (iotaT : TorusFamily W) (hiota : IsKalethaTorusFamily inv W iotaT)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (WF : Type u) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
    (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (jG : PinnedDualTorus dG →* ComplexGL L.n)
    (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (jH : PinnedDualTorus dH →* ComplexGL L.n)
    (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH)
    (hD : IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s)
    (a₀ : AlgebraicFundamentalGroup.Choice F XG.G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (pair : TorusPairingFamily F K WF) (art : Subgroup WF → WF → Kˣ)
    (s₀ sH : WF → ComplexGL L.n) (v : AbsoluteValue F ℝ)
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (ε : ℂ) (hΔ : IsWhittakerNormalized D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ε Δ)
    (t : RigidInnerTwist W XG.G XG.z)
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K))
    (hu : IsInnerTwistCochain F K a₀ (isoPoints t.iso).symm u)
    (γ₁ : affinePoints XH.G (CommAlgCat.of F F))
    (δ₁ : t.target.affinePoints (CommAlgCat.of F F))
    (γ₂ : affinePoints XH.G (CommAlgCat.of F F))
    (δ₂ : t.target.affinePoints (CommAlgCat.of F F)) (v₁ v₂ r : ℂ)
    (hv₁ : IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ γ₁ δ₁ v₁)
    (hv₂ : IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ γ₂ δ₂ v₂)
    (hr : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v
      (isoPoints t.iso).symm u γ₁ δ₁ γ₂ δ₂ r) :
    v₁ = v₂ * r := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have : Algebra.IsAlgebraic F K := inferInstance
  have : Smooth XH.G.X.hom := hXH.reductive.smooth
  have hG : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj XG.G) :=
    hXG.reductive.baseChange_of_algebraicExtension
  have pts : ∀ {X Y Z : CommGroupScheme (Spec (CommRingCat.of F))} (f : X ⟶ Y) (g : Y ⟶ Z)
      (p : affinePoints X.toGrp (CommAlgCat.of F K)),
      affinePointsTarget X.toGrp (CommGroupScheme.groupHom (f ≫ g)) (CommAlgCat.of F K) p =
        affinePointsTarget Y.toGrp (CommGroupScheme.groupHom g) (CommAlgCat.of F K)
          (affinePointsTarget X.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) p) := by
    intro X Y Z f g p
    simp only [affinePointsTarget_apply, comp_groupHom_comp]
  obtain ⟨a₁, b₁, hterms₁, rfl⟩ := hv₁
  obtain ⟨a₂, b₂, hterms₂, rfl⟩ := hv₂
  obtain ⟨c, c', U, left, right, hIFC, rfl⟩ := hr
  rw [deltaIIIOneRel, dite_eq_left hIFC.deltaIIIOne]
  obtain ⟨_, κU, ⟨B, hBlc, ⟨h₁, h₂, x₁, x₂, hh₁, hh₂, hx⟩, rfl⟩,
    ⟨_, _, e, e', _, _, eH, eH', φsc, he, he', heH, heH', hℓ, hℓ', hφsc, -, hright, hsat⟩,
    hRval⟩ := hIFC.deltaIIIOne.choose_spec
  obtain ⟨XS₁, hXS₁, ζS₁, iS₁, φ₁, k₁, jbar₁, sS₁, A₁, hA₁, κA₁, C₁, τ₁, Y₁, d₁, ha₁, -, hκA₁,
    hTV₁, hb₁, hz₁, hinj₁, hiso₁, hφ₁, hj₁, hsS₁, hs₁, hY₁, hC₁⟩ :=
    IsRigidFactorTerms.exists_choiceCocycle hdata hD hΔ t hu hterms₁ hIFC.choice hh₁
      (fun σ => (hx σ).1)
  obtain ⟨XS₂, hXS₂, ζS₂, iS₂, φ₂, k₂, jbar₂, sS₂, A₂, hA₂, κA₂, C₂, τ₂, Y₂, d₂, ha₂, hq₂,
    hκA₂, hTV₂, hb₂, hz₂, hinj₂, hiso₂, hφ₂, hj₂, hsS₂, hs₂, hY₂, hC₂⟩ :=
    IsRigidFactorTerms.exists_choiceCocycle hdata hD hΔ t hu hterms₂ hIFC.choice' hh₂
      (fun σ => (hx σ).2.1)
  have := hiso₁
  have := hiso₂
  obtain ⟨V, p, N, fbar₁, g₁, fbar₂, g₂, ρ, s', hV, hN, hzq₁, hqq₁, hzq₂, hqq₂, hρ, hP, hs'₁,
    hs'₂, hκ'⟩ := exists_commonTorsionObject_of_choices hdata hG hIFC.choice hIFC.choice' he he'
      heH heH' hℓ hℓ' hXS₁ hXS₂ hXG.central ζS₁ ζS₂ hz₁ hz₂ hinj₁ hinj₂ φ₁ φ₂ hφ₁ hφ₂ hj₁ hj₂
      hsS₁ hsS₂ hs₁
  have hρ₁ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (CommGroupScheme.prodInl XS₁.S XS₂.S ≫ p) ≫ ρ = 𝟙 _ := by
    rw [Functor.map_comp, Category.assoc, hρ, baseChange_prodInl_comp_productLift]
  have hρ₂ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (CommGroupScheme.prodInr XS₁.S XS₂.S ≫ p) ≫ ρ =
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom := by
    rw [Functor.map_comp, Category.assoc, hρ, baseChange_prodInr_comp_productLift]
  -- the map `m : U → V` over `F`
  obtain ⟨m, hm₁, hm₂⟩ := exists_hom_of_isInvariantQuotient hIFC.quotient
    (choiceWithTorus a₀ c.inclusion c.isMaximal).scPreimage_isTorus
    (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scPreimage_isTorus hV
    ((choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫ φ₁.hom ≫
      (CommGroupScheme.prodInl XS₁.S XS₂.S ≫ p))
    ((choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus ≫ φ₂.hom ≫
      (CommGroupScheme.prodInr XS₁.S XS₂.S ≫ p)) (by
    rintro y₁ y₂ ⟨z, hz₁', hz₂'⟩
    have hc₂ : scTorusPoints F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) y₂ ∈
        Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K)) := by
      rw [hz₂']; exact z.2
    have hc₁ : scTorusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) y₁ ∈
        Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K)) := by
      rw [hz₁']; exact Subgroup.inv_mem _ z.2
    have e₂ := iS_phi_scToTorus_eq a₀ c'.inclusion c'.isMaximal iS₂ φ₂ _ hφ₂ y₂ hc₂
    have e₁ := iS_phi_scToTorus_eq a₀ c.inclusion c.isMaximal iS₁ φ₁ _ hφ₁ y₁ hc₁
    have hmem : (affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ₁.hom)
          (CommAlgCat.of F K) (affinePointsTarget _ (CommGroupScheme.groupHom
            (choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus) (CommAlgCat.of F K) y₁),
        affinePointsTarget c'.torus.toGrp (CommGroupScheme.groupHom φ₂.hom)
          (CommAlgCat.of F K) (affinePointsTarget _ (CommGroupScheme.groupHom
            (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus) (CommAlgCat.of F K) y₂)) ∈
        centralPointPairs K iS₁ iS₂ := by
      simp only [centralPointPairs, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rw [e₂]
        exact coverPoints_scTorusPoints_mem_center a₀ c'.inclusion c'.isMaximal y₂ hc₂
      · rw [e₁, e₂, hz₁', hz₂', map_inv]
    have := hP _ hmem
    rw [pts _ (φ₁.hom ≫ _), pts φ₁.hom, pts _ (φ₂.hom ≫ _), pts φ₂.hom]
    exact this)
  -- the comparison cocycle `e = m(B) a₁(A₁) a₂(A₂)⁻¹` of `V`
  let : CommGroup (affinePoints V.toGrp (CommAlgCat.of F K)) := Hom.commGroup
  let eV : Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K)) :=
    ⟨fun σ => affinePointsTarget U.toGrp (CommGroupScheme.groupHom m) (CommAlgCat.of F K)
        (B.val σ) *
      affinePointsTarget _ (CommGroupScheme.groupHom
          ((choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫ φ₁.hom ≫
            (CommGroupScheme.prodInl XS₁.S XS₂.S ≫ p))) (CommAlgCat.of F K) (A₁.val σ) *
      (affinePointsTarget _ (CommGroupScheme.groupHom
          ((choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus ≫ φ₂.hom ≫
            (CommGroupScheme.prodInr XS₁.S XS₂.S ≫ p))) (CommAlgCat.of F K) (A₂.val σ))⁻¹,
      fun σ τ => by
        simp only [B.property σ τ, A₁.property σ τ, A₂.property σ τ, map_mul,
          Langlands.Endoscopy.Rigid.affinePointsTarget_smul, smul_mul', smul_inv']
        exact cocycle_identity _ _ _ _ _ _⟩
  have heV : IsLocallyConstant eV.val := by
    have i₁ := hBlc.comp
      (affinePointsTarget U.toGrp (CommGroupScheme.groupHom m) (CommAlgCat.of F K))
    have i₂ := hA₁.comp (affinePointsTarget _ (CommGroupScheme.groupHom
      ((choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫ φ₁.hom ≫
        (CommGroupScheme.prodInl XS₁.S XS₂.S ≫ p))) (CommAlgCat.of F K))
    have i₃ := (hA₂.comp (affinePointsTarget _ (CommGroupScheme.groupHom
      ((choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus ≫ φ₂.hom ≫
        (CommGroupScheme.prodInr XS₁.S XS₂.S ≫ p))) (CommAlgCat.of F K))).comp (fun y => y⁻¹)
    exact (i₁.comp₂ i₂ (· * ·)).comp₂ i₃ (· * ·)
  have hcoc : ∀ σ, eV.val σ =
      affinePointsTarget U.toGrp (CommGroupScheme.groupHom m) (CommAlgCat.of F K) (B.val σ) *
        affinePointsTarget _ (CommGroupScheme.groupHom
            ((choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫ φ₁.hom ≫
              (CommGroupScheme.prodInl XS₁.S XS₂.S ≫ p))) (CommAlgCat.of F K) (A₁.val σ) *
        (affinePointsTarget _ (CommGroupScheme.groupHom
            ((choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus ≫ φ₂.hom ≫
              (CommGroupScheme.prodInr XS₁.S XS₂.S ≫ p))) (CommAlgCat.of F K) (A₂.val σ))⁻¹ :=
    fun σ => rfl
  -- its Tate–Nakayama value
  have hκ : ∀ lam : Ylat F K V,
      (torusDualFixed (torusTorsionObject V N) s').val (Multiplicative.ofAdd lam) =
        c.sT (Multiplicative.ofAdd
          (lam ≫ ρ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv)) :=
    fun lam => (torusDualFixed_apply _ s' lam).trans (hκ' lam)
  have hv := hasTorusValue_comparisonCocycle hdata hD.dualGroup.injective hD.dualTori.torus
    hIFC.choice hIFC.choice' he he' heH heH' hℓ hℓ' hIFC.quotient φsc hφsc hright hsat
    hXS₁.isTorus hV φ₁ φ₂ (CommGroupScheme.prodInl XS₁.S XS₂.S ≫ p)
    (CommGroupScheme.prodInr XS₁.S XS₂.S ≫ p) ρ hρ₁ hρ₂ hκ m hm₁ hm₂ B hBlc A₁ hA₁ A₂ hA₂ eV
    heV hcoc hκA₁ hκA₂ hRval hTV₁ hTV₂
  -- the two rigid cocycles in `V`
  have hY : ∀ w, affinePointsTarget XS₁.S.toGrp (CommGroupScheme.groupHom
        (CommGroupScheme.prodInl XS₁.S XS₂.S ≫ p)) (CommAlgCat.of F K) (Y₁ w) =
      affinePointsTarget XS₂.S.toGrp (CommGroupScheme.groupHom
        (CommGroupScheme.prodInr XS₁.S XS₂.S ≫ p)) (CommAlgCat.of F K) (Y₂ w) := by
    intro w
    have hmem : ((Y₁ w)⁻¹, Y₂ w) ∈ centralPointPairs K iS₁ iS₂ := by
      simp only [centralPointPairs, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rw [hY₂ w]
        exact coverPoints_inv_mul_cocycle_mem_center a₀ t hu w
      · rw [map_inv, hY₁ w, hY₂ w]
    have := hP _ hmem
    dsimp only at this
    rw [map_inv, inv_mul_eq_one] at this
    exact this
  have hcomp := fun w => torusCocycle_comparison (W := W)
    (choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus
    (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus φ₁.hom φ₂.hom
    (CommGroupScheme.prodInl XS₁.S XS₂.S ≫ p) (CommGroupScheme.prodInr XS₁.S XS₂.S ≫ p)
    left right m hm₁ hm₂ x₁ A₁.val x₂ A₂.val B.val (fun σ => (hx σ).2.2) τ₁ τ₂
    (fun w => C₁.val.val w) Y₁ (fun w => C₂.val.val w) Y₂ hC₁ hC₂ hY eV.val hcoc w
  have hpair := torusPairing_eq_mul_of_cocycle_comparison hinv hiota hXS₁ hXS₂
    (torusTorsionObject_valid hV hN) (CommGroupScheme.prodInl XS₁.S XS₂.S ≫ p) fbar₁ g₁ hzq₁
    hqq₁ (CommGroupScheme.prodInr XS₁.S XS₂.S ≫ p) fbar₂ g₂ hzq₂ hqq₂ sS₁ sS₂ s' hs'₁ hs'₂
    C₁ C₂ eV heV _ hcomp (torusDualFixed _ s') (torusDualFixed_apply _ s') hv
  have hb : b₂ = b₁ * (hIFC.deltaIIIOne.choose * d₁⁻¹ * d₂) := by
    rw [hb₁, hb₂, hpair]
  have hb0 := b₁.ne_zero
  have hR0 := (hIFC.deltaIIIOne.choose).ne_zero
  have hd₁0 := d₁.ne_zero
  have hd₂0 := d₂.ne_zero
  rw [ha₁, ha₂, hb]
  push_cast
  field_simp

/-- **Kaletha 2016, Proposition 5.6 (second assertion).** The normalized factor (5.1) is an
absolute transfer factor for the inner form (`RigidFactorWeilTransferStatement`). A transfer factor
`Δ` normalized at a pair with admissible choices is Whittaker normalized
(`IsTransferFactorAt.isWhittakerNormalized`), and `rigidFactorTransfer_of_isWhittakerNormalized`
applies. -/
theorem rigidFactorWeilTransfer : RigidFactorWeilTransferStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ inv hinv W hW iotaT hiota hsurj WF _ _ L D q XG _ _ hXG dG jG xG
    XH _ _ _ hXH dH jH xH ℓ ζ s a₀ _ _ dsc pair art s₀ sH v hs hdata Δ γH γG _ _ ⟨c, hc⟩ hΔ t u hu
    γ₁ δ₁ γ₂ δ₂ v₁ v₂ r _ _ hv₁ hv₂ hr
  exact rigidFactorTransfer_of_isWhittakerNormalized F K inv hinv W hW iotaT hiota hsurj WF L D q
    XG hXG dG jG xG XH hXH dH jH xH ℓ ζ s hs.refined a₀ dsc pair art s₀ sH v hdata Δ _
    (hΔ.isWhittakerNormalized hc) t u hu γ₁ δ₁ γ₂ δ₂ v₁ v₂ r hv₁ hv₂ hr

end Main

end Langlands.Endoscopy.Rigid
