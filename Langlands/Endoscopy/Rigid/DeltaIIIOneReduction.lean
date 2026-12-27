import Langlands.Endoscopy.Rigid.InflationPairing
import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.LocalDuality.TorusCupDescent

/-! # `Δ_III₁` at a stable conjugate through the rigid pairing

Let `δ ∈ G(F)` be the image of a point `γ_T` of a maximal torus `S → G` whose `K`-points are the
centralizer of `δ`, and `δ₀ ∈ G(F)` stably conjugate to `δ`. The value of `Δ_III₁(γ_H, δ₀)` of
Langlands–Shelstad (3.4), computed with `S` and the character `s_T`, is
`⟨inv(δ, δ₀), ṡ_S⟩⁻¹`, where `inv(δ, δ₀) ∈ H¹(u → W, Z → S)` is Kaletha's invariant for the
trivial rigid inner twist and `ṡ_S` restricts to `s_T` on `X_*(S)`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.TransferFactor LocalDuality Multiplicative
open scoped _root_.CategoryTheory.MonObj

universe u v w

set_option backward.isDefEq.respectTransparency false

section Injective

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K] (W : UExtension F K)
  {G : Type v} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G] {Z : Subgroup G}
  {G' : Type w} [Group G'] [MulDistribMulAction (K ≃ₐ[F] K) G'] {Z' : Subgroup G'}

/-- Along a bijective Galois-equivariant homomorphism `f : G → G'`, the map
`H¹(u → W, Z → G) → H¹(u → W, Z' → G')` is injective. -/
theorem RigidH1.map_injective (f : G →* G')
    (hf : ∀ (σ : K ≃ₐ[F] K) (g : G), f (σ • g) = σ • f g) (hfZ : ∀ g ∈ Z, f g ∈ Z')
    (hbij : Function.Bijective f) : Function.Injective (RigidH1.map W f hf hfZ) := by
  intro x y hxy
  induction x using Quotient.inductionOn with | h z₁ => ?_
  induction y using Quotient.inductionOn with | h z₂ => ?_
  obtain ⟨a, ha⟩ := Quotient.exact hxy
  obtain ⟨a', rfl⟩ := hbij.2 a
  refine Quotient.sound ⟨a', fun w => hbij.1 ?_⟩
  have h := ha w
  change f (z₂.val.val w) = (f a')⁻¹ * f (z₁.val.val w) * W.proj w • f a' at h
  rw [map_mul, map_mul, map_inv, W.smul_def, hf]
  exact h

end Injective

section Reduction

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- The `Aut(K/F)`-fixed character `λ ↦ ṡ(q_* λ)` of `X_*(S)` defined by `ṡ ∈ [Ŝ̄]⁺`: it is fixed
because `q_*` carries `σ λ - λ` into `I Y`. -/
def torusDualFixed (X : TorusObject F) (s : TorusDualPlus (K := K) X) :
    fixedDual (torusAction F K X.S) :=
  ⟨s.comp ((augmentationImage (K := K) X.q).mkQ ∘ₗ latticeMap X.q).toAddMonoidHom.toMultiplicative,
    fun σ lam => by
      change s (ofAdd (YbarPlus.mk X.q (latticeMap X.q (torusAction F K X.S σ lam)))) =
        s (ofAdd (YbarPlus.mk X.q (latticeMap X.q lam)))
      congr 2
      refine (Submodule.Quotient.eq _).mpr ?_
      rw [← map_sub]
      exact latticeMap_mem_augmentationImage X.q (Submodule.subset_span ⟨(σ, lam), rfl⟩)⟩

omit [IsSepClosure F K] in
theorem torusDualFixed_apply (X : TorusObject F) (s : TorusDualPlus (K := K) X)
    (lam : Ylat F K X.S) :
    (torusDualFixed X s).val (ofAdd lam) = s (ofAdd (YbarPlus.mk X.q (latticeMap X.q lam))) :=
  rfl

variable {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

omit [IsSepClosure F K] in
/-- If the map `S(K) → G(K)` of a maximal torus `iS` identifies `S(K)` with the centralizer of
the image `δ` of `γ_T`, then the centralizer of `γ_T` in `G(K)` lies in `S(K)`. -/
theorem centralizerLeTorus_of_surjective (a₀ : AlgebraicFundamentalGroup.Choice F G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (iS : S.toGrp ⟶ G) (hiS : IsMaximalTorus iS)
    (γT : affinePoints S.toGrp (CommAlgCat.of F F)) {δK : RationalPoint K G}
    (hδK : δK.val = torusPoints F K (choiceWithTorus a₀ iS hiS) (GaloisPoint.extend F K S.toGrp γT))
    (κ : affinePoints S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δK.val))
    (hκ : Function.Surjective κ)
    (hκS : ∀ x, (κ x : G.affinePoints (CommAlgCat.of F K)) =
      affinePointsTarget S.toGrp iS (CommAlgCat.of F K) x) :
    CentralizerLeTorus F K (choiceWithTorus a₀ iS hiS) γT := by
  intro g hg
  have hmem : g ∈ pointCentralizer δK.val := by
    rw [pointCentralizer, Subgroup.mem_centralizer_iff]
    rintro m rfl
    rw [hδK]
    exact hg.symm
  obtain ⟨x, hx⟩ := hκ ⟨g, hmem⟩
  exact ⟨x, by rw [← hκS, hx]⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsGalois F K]

/-- `Δ_III₁` at a stable conjugate is the inverse of the rigid pairing (Langlands–Shelstad §3.4,
Kaletha 2016 §5.3): let `iS : S → G` be a maximal torus of an object `[Z → S]` of `𝒯`, `γ_T ∈ S(F)`
with image `δ` in `G(K)`, `κ : S(K) → G(K)_δ` the bijection given by `iS`, `d` a stable conjugate
`δ₀ ∈ G(F)` of `δ` for the trivial rigid inner twist, and `c ∈ H¹(u → W, Z → S)` mapping to the
invariant `inv(δ, δ₀)` under `κ`. If `ṡ ∈ [Ŝ̄]⁺` satisfies `ṡ(q_* λ) = s_T(λ)` for `λ ∈ X_*(S)`,
then every value `v` of `Δ_III₁(γ_H, δ₀) = ⟨inv(γ_H, δ₀), s_T⟩⁻¹` computed with `S` is
`⟨c, ṡ⟩⁻¹`. -/
theorem isDeltaIIIOneValue_stableConjugate
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : ∀ y, inv y = GaloisCohomology.Local.invariant F K y)
    {W : UExtension F K} {iotaT : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iotaT)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (hz : IsCentral z) (a₀ : AlgebraicFundamentalGroup.Choice F G)
    (XS : TorusObject F) (hXS : XS.IsValid K) (iS : XS.S.toGrp ⟶ G) (hiS : IsMaximalTorus iS)
    (γT : affinePoints XS.S.toGrp (CommAlgCat.of F F)) {δK : RationalPoint K G}
    (hδK : δK.val =
      torusPoints F K (choiceWithTorus a₀ iS hiS) (GaloisPoint.extend F K XS.S.toGrp γT))
    (d : StableConjugate (RigidInnerTwist.trivial W G z) δK)
    (δ₀ : affinePoints G (CommAlgCat.of F F)) (hδ₀ : d.point = GaloisPoint.extend F K G δ₀)
    (κ : affinePoints XS.S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δK.val))
    (hκσ : ∀ (σ : K ≃ₐ[F] K) (x : affinePoints XS.S.toGrp (CommAlgCat.of F K)),
      κ (σ • x) = σ • κ x)
    (hκZ : ∀ x ∈ pointSubgroup K XS.z,
      κ x ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δK.val))
    (hκ : Function.Bijective κ)
    (hκS : ∀ x, (κ x : G.affinePoints (CommAlgCat.of F K)) =
      affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) x)
    (cl : SchemeRigidH1 W XS.z) (hcl : RigidH1.map W κ hκσ hκZ cl = invariant hz hsurj d)
    (sS : TorusDualPlus (K := K) XS)
    (sT : Multiplicative ((choiceWithTorus a₀ iS hiS).lattice K) →* ℂˣ)
    (hsT : ∀ lam : Ylat F K XS.S,
      sS (ofAdd (YbarPlus.mk XS.q (latticeMap XS.q lam))) = sT (ofAdd lam))
    {v : ℂˣ} (hv : IsDeltaIIIOneValue F K (choiceWithTorus a₀ iS hiS) δ₀ γT sT v) :
    v = (torusPairing iotaT XS hXS cl sS)⁻¹ := by
  obtain ⟨-, κsc, ⟨zc, hzc, ⟨h, hconj, hzh⟩, rfl⟩, hκsc, hval⟩ := hv
  have hg : d.conj * δK.val * d.conj⁻¹ = GaloisPoint.extend F K G δ₀ := d.conj_eq.trans hδ₀
  -- `π(h) g` centralizes `δ`
  have hy : coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj ∈ pointCentralizer δK.val := by
    rw [pointCentralizer, Subgroup.mem_centralizer_iff]
    rintro m rfl
    have e : coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj * δK.val *
        (coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj)⁻¹ = δK.val := by
      calc _ = coverPoints F K (choiceWithTorus a₀ iS hiS) h * (d.conj * δK.val * d.conj⁻¹) *
            (coverPoints F K (choiceWithTorus a₀ iS hiS) h)⁻¹ := by group
        _ = δK.val := by rw [hg, hconj, hδK]
    calc δK.val * (coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj) =
        (coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj * δK.val *
          (coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj)⁻¹) *
          (coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj) := by rw [e]
      _ = _ := by group
  -- the image of `inv(γ_H, δ₀)` in `H¹(F, S)` and its values in `G(K)`
  have hf : ∀ (σ : K ≃ₐ[F] K)
      (p : affinePoints (choiceWithTorus a₀ iS hiS).scTorus.toGrp (CommAlgCat.of F K)),
      affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ iS hiS).scToTorus)
          (CommAlgCat.of F K) (σ • p) =
        σ • affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ iS hiS).scToTorus)
          (CommAlgCat.of F K) p :=
    fun σ p => affinePointsTarget_smul _ σ p
  have hzSval : ∀ σ : K ≃ₐ[F] K, affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K)
      (affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ iS hiS).scToTorus)
        (CommAlgCat.of F K) (zc.val σ)) =
      coverPoints F K (choiceWithTorus a₀ iS hiS) h *
        (σ • coverPoints F K (choiceWithTorus a₀ iS hiS) h)⁻¹ := by
    intro σ
    have h1 := torusPoints_scToTorus (K := K) (choiceWithTorus a₀ iS hiS) (zc.val σ)
    rw [hzh σ, map_mul, map_inv] at h1
    have h2 : coverPoints F K (choiceWithTorus a₀ iS hiS) (σ • h) =
        σ • coverPoints F K (choiceWithTorus a₀ iS hiS) h :=
      affinePointsTarget_smul _ σ h
    rw [h2] at h1
    exact h1
  -- the rigid class is inflated from that image
  have hcl' : cl = schemeInflation W XS.z
      (torusH1Map F K (choiceWithTorus a₀ iS hiS).scToTorus (lcClass zc hzc)) := by
    apply RigidH1.map_injective W κ hκσ hκZ hκ
    rw [hcl, schemeInflation, inflation_eq_mk (W := W) _ (LocalDuality.mapCocycle _ hf zc)
      (hzc.comp (affinePointsTarget _
        (CommGroupScheme.groupHom (choiceWithTorus a₀ iS hiS).scToTorus) (CommAlgCat.of F K)))
      rfl]
    refine Quotient.sound ⟨⟨coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj, hy⟩⁻¹,
      fun w => Subtype.ext ?_⟩
    change (κ (affinePointsTarget _
        (CommGroupScheme.groupHom (choiceWithTorus a₀ iS hiS).scToTorus)
          (CommAlgCat.of F K) (zc.val (W.proj w))) : G.affinePoints (CommAlgCat.of F K)) =
      (coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj)⁻¹⁻¹ *
        (d.conj⁻¹ * 1 * W.proj w • d.conj) *
        W.proj w • (coverPoints F K (choiceWithTorus a₀ iS hiS) h * d.conj)⁻¹
    rw [hκS, hzSval, inv_inv, smul_inv', smul_mul', mul_one]
    group
  -- the pairing of the rigid class is the Tate–Nakayama value of its image in `H¹(F, S)`
  obtain ⟨b, hb, -⟩ := existsUnique_hasTorusValue F K XS.S hXS.isTorus (torusDualFixed XS sS)
    (torusH1Map F K (choiceWithTorus a₀ iS hiS).scToTorus (lcClass zc hzc))
  have hpair : torusPairing iotaT XS hXS cl sS = b := by
    rw [hcl']
    exact torusPairing_schemeInflation hinv hiota XS hXS _ sS (torusDualFixed XS sS)
      (torusDualFixed_apply XS sS) hb
  have hpull : IsDualPullback F K (choiceWithTorus a₀ iS hiS).scToTorus κsc
      (torusDualFixed XS sS) := by
    intro m
    rw [hκsc, torusDualFixed_apply, hsT]
    rfl
  have hvb := torusCupDescent F K (choiceWithTorus a₀ iS hiS).scTorus XS.S
    (choiceWithTorus a₀ iS hiS).scPreimage_isTorus hXS.isTorus
    (choiceWithTorus a₀ iS hiS).scToTorus κsc (torusDualFixed XS sS) hpull (lcClass zc hzc) v⁻¹ b
    hval hb
  rw [hpair, ← hvb, inv_inv]

/-- `deltaIIIOne` at a stable conjugate `δ₀`, when `Δ_III₁(γ_H, δ₀)` has a value: with the data
of `isDeltaIIIOneValue_stableConjugate`, it is `⟨c, ṡ⟩⁻¹`. -/
theorem deltaIIIOne_stableConjugate
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : ∀ y, inv y = GaloisCohomology.Local.invariant F K y)
    {W : UExtension F K} {iotaT : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iotaT)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (hz : IsCentral z) (a₀ : AlgebraicFundamentalGroup.Choice F G)
    (XS : TorusObject F) (hXS : XS.IsValid K) (iS : XS.S.toGrp ⟶ G) (hiS : IsMaximalTorus iS)
    (γT : affinePoints XS.S.toGrp (CommAlgCat.of F F)) {δK : RationalPoint K G}
    (hδK : δK.val =
      torusPoints F K (choiceWithTorus a₀ iS hiS) (GaloisPoint.extend F K XS.S.toGrp γT))
    (d : StableConjugate (RigidInnerTwist.trivial W G z) δK)
    (δ₀ : affinePoints G (CommAlgCat.of F F)) (hδ₀ : d.point = GaloisPoint.extend F K G δ₀)
    (κ : affinePoints XS.S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δK.val))
    (hκσ : ∀ (σ : K ≃ₐ[F] K) (x : affinePoints XS.S.toGrp (CommAlgCat.of F K)),
      κ (σ • x) = σ • κ x)
    (hκZ : ∀ x ∈ pointSubgroup K XS.z,
      κ x ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δK.val))
    (hκ : Function.Bijective κ)
    (hκS : ∀ x, (κ x : G.affinePoints (CommAlgCat.of F K)) =
      affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) x)
    (cl : SchemeRigidH1 W XS.z) (hcl : RigidH1.map W κ hκσ hκZ cl = invariant hz hsurj d)
    (sS : TorusDualPlus (K := K) XS)
    (sT : Multiplicative ((choiceWithTorus a₀ iS hiS).lattice K) →* ℂˣ)
    (hsT : ∀ lam : Ylat F K XS.S,
      sS (ofAdd (YbarPlus.mk XS.q (latticeMap XS.q lam))) = sT (ofAdd lam))
    (hex : ∃ v, IsDeltaIIIOneValue F K (choiceWithTorus a₀ iS hiS) δ₀ γT sT v) :
    deltaIIIOne F K (choiceWithTorus a₀ iS hiS) δ₀ γT sT = (torusPairing iotaT XS hXS cl sS)⁻¹ :=
  isDeltaIIIOneValue_stableConjugate hinv hiota hsurj hz a₀ XS hXS iS hiS γT hδK d δ₀ hδ₀ κ hκσ
    hκZ hκ hκS cl hcl sS sT hsT
    (isDeltaIIIOneValue_deltaIIIOne F K (choiceWithTorus a₀ iS hiS) δ₀ γT sT hex)

end Reduction

end Langlands.Endoscopy.Rigid
