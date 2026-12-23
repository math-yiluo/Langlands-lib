import Langlands.GroupScheme.Reductive.CenterInMaximalTorus
import Langlands.GroupScheme.SplitExistence.GeometricPoints
import Langlands.GroupScheme.Cartan.Induction
import Langlands.Endoscopy.Rigid.IsocrystalFactor
import Langlands.Endoscopy.Rigid.BasicTorusMap
import Langlands.Endoscopy.Rigid.RefinedDatum
import Langlands.Endoscopy.Rigid.DExtensionCoordinate

/-! # The basic cocycle of a torus attached to an extended pure inner twist
("vs isocrystals", §4.2) -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- A central homomorphism into a connected reductive group over a field factors through every
maximal torus. -/
theorem IsCentral.exists_hom_factor_maximalTorus {k : Type u} [Field k]
    {G Z : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) {c : Z ⟶ G} (hc : IsCentral c) (i : T.toGrp ⟶ G)
    (hi : IsMaximalTorus i) : ∃ cT : Z ⟶ T.toGrp, cT ≫ i = c := by
  have hle : center G ≤ SubgroupFunctor.range i := by
    rw [← maximalTorusCentralizer k G hG T i hi]
    intro U g hg V a t
    exact hg V a (t ≫ i.hom.hom)
  have hrange : SubgroupFunctor.range c ≤ SubgroupFunctor.range i := by
    intro U g hg
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.1 hg
    subst hy
    exact hle U (hc U y)
  exact SplitExistence.exists_hom_factor i hi.2.1 c
    ((factorsThrough_hom_iff_range_le c i).2 hrange)

/-- A central homomorphism from a commutative group scheme into a connected reductive group
over a field factors through every maximal torus, as a homomorphism of commutative group
schemes. -/
theorem IsCentral.exists_factor_maximalTorus {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} {C T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) {c : C.toGrp ⟶ G} (hc : IsCentral c) (i : T.toGrp ⟶ G)
    (hi : IsMaximalTorus i) : ∃ cT : C ⟶ T, CommGroupScheme.groupHom cT ≫ i = c := by
  obtain ⟨g, hg⟩ := hc.exists_hom_factor_maximalTorus hG i hi
  exact ⟨Additive.ofMul g, hg⟩

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit GroupScheme Langlands.Endoscopy.TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

omit [IsGalois F K] in
/-- For an extended pure inner twist `(ψ, x)`, a rational `δ` and `g` with `ψ(g δ g⁻¹)` rational,
`g⁻¹ x(e) σ_e(g)` centralizes `δ`. -/
theorem extendedValue_mem (E : DExtension F K) {G G' : GroupScheme (Spec (CommRingCat.of F))}
    {C : CommGroupScheme (Spec (CommRingCat.of F))} {c : C.toGrp ⟶ G}
    {ψ : LocalGroupIso G G' (pointTest F K)} {x : {z // IsBasicCocycle E c z}}
    (hx : IsExtendedPureInnerTwist E c ψ x) (δ : G.affinePoints (CommAlgCat.of F K))
    (hδ : ∀ σ : K ≃ₐ[F] K, σ • δ = δ) (g : G.affinePoints (CommAlgCat.of F K))
    (hg : ∀ σ : K ≃ₐ[F] K, σ • (isoPoints ψ) (g * δ * g⁻¹) = (isoPoints ψ) (g * δ * g⁻¹))
    (e : E.carrier) :
    g⁻¹ * x.val.val e * E.proj e • g ∈ pointCentralizer δ := by
  have key : x.val.val e * (E.proj e • g) * δ * (E.proj e • g)⁻¹ *
      (x.val.val e)⁻¹ = g * δ * g⁻¹ := by
    have h := hx e (E.proj e • (g * δ * g⁻¹))
    rw [inv_smul_smul, hg, MulEquiv.symm_apply_apply, smul_mul', smul_mul', hδ, smul_inv'] at h
    rw [h]
    group
  rw [pointCentralizer, Subgroup.mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  have : g⁻¹ * x.val.val e * E.proj e • g * h *
      (g⁻¹ * x.val.val e * E.proj e • g)⁻¹ = h := by
    calc _ = g⁻¹ * (x.val.val e * (E.proj e • g) * h * (E.proj e • g)⁻¹ *
          (x.val.val e)⁻¹) * g := by group
      _ = h := by rw [key]; group
  calc h * (g⁻¹ * x.val.val e * E.proj e • g) =
      (g⁻¹ * x.val.val e * E.proj e • g * h *
        (g⁻¹ * x.val.val e * E.proj e • g)⁻¹) *
          (g⁻¹ * x.val.val e * E.proj e • g) := by rw [this]
    _ = _ := by group

section Center

variable {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}

omit [IsGalois F K] in
/-- Let `zH : Z → H` be central and the canonical embedding attached to `zG : Z → G`
(`IsCanonicalCenterEmbedding`), `f : T_H → T` an admissible embedding of maximal tori, and
`zT : Z → T` a lift of `zG` through `i : T → G`. Then for every `j : T → H` with `f ≫ j = i_H`,
`zT ≫ j = zH`: the centre of `H` lies in `T_H`, and `f` carries its copy of `Z` to `zT`. -/
theorem IsCanonicalCenterEmbedding.comp_eq {Z : GroupScheme (Spec (CommRingCat.of F))}
    {zG : Z ⟶ G} {zH : Z ⟶ H} (hcan : IsCanonicalCenterEmbedding dG dH ℓ zG zH)
    (hH : IsConnectedReductive H) (hzH : IsCentral zH)
    {T TH : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {iH : TH.toGrp ⟶ H}
    (hiH : IsMaximalTorus iH) {f : TH ⟶ T} (hadm : IsAdmissibleEmbedding dG dH ℓ i iH f)
    {zT : Z ⟶ T.toGrp} (hzT : zT ≫ i = zG) {j : T.toGrp ⟶ H}
    (hj : CommGroupScheme.groupHom f ≫ j = iH) : zT ≫ j = zH := by
  obtain ⟨zTH, hzTH⟩ := hzH.exists_hom_factor_maximalTorus hH iH hiH
  rw [← hcan T TH i iH f zT zTH hadm hzT hzTH, Category.assoc, hj, hzTH]

omit [IsGalois F K] in
/-- The version of `IsCanonicalCenterEmbedding.comp_eq` for finite central subgroups identified
through isomorphisms: if `zs ≫ i = ζ_S ≫ zG` and the canonical embedding of `Z` into `H` is
`ζ ≫ zH'`, then `zs ≫ j = (ζ_S ≪≫ ζ) ≫ zH'`. -/
theorem IsCanonicalCenterEmbedding.comp_eq_iso {ZS Z Z' : GroupScheme (Spec (CommRingCat.of F))}
    {zG : Z ⟶ G} {zH' : Z' ⟶ H} (ζS : ZS ≅ Z) (ζ : Z ≅ Z')
    (hcan : IsCanonicalCenterEmbedding dG dH ℓ zG (ζ.hom ≫ zH'))
    (hH : IsConnectedReductive H) (hzH' : IsCentral zH')
    {T TH : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {iH : TH.toGrp ⟶ H}
    (hiH : IsMaximalTorus iH) {f : TH ⟶ T} (hadm : IsAdmissibleEmbedding dG dH ℓ i iH f)
    {zs : ZS ⟶ T.toGrp} (hzs : zs ≫ i = ζS.hom ≫ zG) {j : T.toGrp ⟶ H}
    (hj : CommGroupScheme.groupHom f ≫ j = iH) : zs ≫ j = (ζS ≪≫ ζ).hom ≫ zH' := by
  have h := hcan.comp_eq hH (hzH'.comp ζ.hom) hiH hadm (zT := ζS.inv ≫ zs)
    (by rw [Category.assoc, hzs, Iso.inv_hom_id_assoc]) hj
  rw [Iso.trans_hom, Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc]

end Center

variable {W : UExtension F K} {E : DExtension F K} {f : W.carrier →* E.carrier}
  {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}
  {C : CommGroupScheme (Spec (CommRingCat.of F))} {cG : C.toGrp ⟶ G}

/-- The basic cocycle `z_S(e) = κ⁻¹(g⁻¹ x_iso(e) σ_e(g))` of `𝓔` in a maximal torus `S` of `G`
("vs isocrystals", §4.2, p. 16), for an extended pure inner twist `(ψ, x_iso)` whose composite
with the push-out map `f : W → 𝓔` is the rigid inner twist `t = (ψ, x_rig)`. Here `δ` is rational,
`g = d.conj` with `ψ(g δ g⁻¹)` rational, `κ : S(K) → G(K)_δ` is a Galois-equivariant bijection given
by `iS : S → G`, and `cS : C → S` lifts the centre `cG : C → G` through `iS`. Then:

* `κ(z_S(e)) = g⁻¹ x_iso(e) σ_e(g)`;
* on `𝔻`, `z_S` is `x ↦ (cS_* λ)(x_E)` for a cocharacter `λ` of `C` and a level `E`;
* if `c ∈ H¹(u → W, Z_S → S)` maps to the invariant `inv(δ, δ')` of `d` under `κ`, then the image
  of `c` in `H¹(u → W, S → S)` is the image of `[z_S]` under the comparison map (3.14). -/
theorem extendedTorusCocycle_exists (hf : IsPushoutMap W E f) (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (hcG : IsCentral cG) (t : RigidInnerTwist W G z) (x : {z // IsBasicCocycle E cG z})
    (hxt : IsExtendedPureInnerTwist E cG t.iso x) (hx : ∀ w, t.cocycle.val.val w = x.val.val (f w))
    {δ : RationalPoint K G} (d : StableConjugate t δ)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {ZS : GroupScheme (Spec (CommRingCat.of F))}
    (zs : ZS ⟶ S.toGrp) (iS : S.toGrp ⟶ G) (cS : C ⟶ S)
    (hcS : CommGroupScheme.groupHom cS ≫ iS = cG)
    (κ : affinePoints S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δ.val))
    (hκ : Function.Bijective κ)
    (hκσ : ∀ (σ : K ≃ₐ[F] K) (s : affinePoints S.toGrp (CommAlgCat.of F K)),
      κ (σ • s) = σ • κ s)
    (hκZ : ∀ s ∈ pointSubgroup K zs,
      κ s ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δ.val))
    (hκi : ∀ s, (κ s : G.affinePoints (CommAlgCat.of F K)) =
      affinePointsTarget S.toGrp iS (CommAlgCat.of F K) s)
    (c : SchemeRigidH1 W zs) (hc : RigidH1.map W κ hκσ hκZ c = invariant hz hsurj d) :
    ∃ zS : {z // IsBasicCocycle E (𝟙 S.toGrp) z},
      (∀ e, (κ (zS.val.val e) : G.affinePoints (CommAlgCat.of F K)) =
        d.conj⁻¹ * x.val.val e * E.proj e • d.conj) ∧
      (∃ (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (lam : Ylat F K C), ∀ xD : DPoints F K,
        zS.val.val (E.incl xD) = cocharacterEvalHom (latticeMap cS lam) (xD.val N)) ∧
      schemeMap W zs (𝟙 S.toGrp) (𝟙 S.toGrp) zs (by simp) c =
        comparisonMap hf (𝟙 S.toGrp) (BasicH1.mk E (𝟙 S.toGrp) zS) := by
  set κe := MulEquiv.ofBijective κ hκ with hκe
  have hκe_apply : ∀ s, κe s = κ s := fun _ => rfl
  have hsymm : ∀ (σ : K ≃ₐ[F] K) (a : ↥(pointCentralizer δ.val)),
      κe.symm (σ • a) = σ • κe.symm a := by
    intro σ a
    apply κe.injective
    rw [MulEquiv.apply_symm_apply, hκe_apply, hκσ, ← hκe_apply, MulEquiv.apply_symm_apply]
  have hmem : ∀ e, d.conj⁻¹ * x.val.val e * E.proj e • d.conj ∈ pointCentralizer δ.val :=
    extendedValue_mem E hxt δ.val δ.property d.conj (fun σ => by rw [d.conj_eq, d.rational])
  let u : E.carrier → ↥(pointCentralizer δ.val) := fun e => ⟨_, hmem e⟩
  have hu : ∀ v w, u (v * w) = u v * E.proj v • u w := by
    intro v w
    apply Subtype.ext
    change d.conj⁻¹ * x.val.val (v * w) * E.proj (v * w) • d.conj =
      d.conj⁻¹ * x.val.val v * E.proj v • d.conj *
        E.proj v • (d.conj⁻¹ * x.val.val w * E.proj w • d.conj)
    rw [x.val.property, map_mul, mul_smul, smul_mul', smul_mul', smul_inv']
    change d.conj⁻¹ * (x.val.val v * E.proj v • x.val.val w) * E.proj v • E.proj w • d.conj = _
    group
  have hulc : IsLocallyConstant u := by
    refine IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective
    exact ((IsLocallyConstant.const _).mul x.property.1).mul
      (d.smooth.comp_continuous E.continuous_proj)
  obtain ⟨N, lam, hlam⟩ := x.property.2
  have hcen := pointSubgroup_le_center (K := K) hcG
  have hincl : ∀ xD : DPoints F K,
      κe.symm (u (E.incl xD)) = cocharacterEvalHom (latticeMap cS lam) (xD.val N) := by
    intro xD
    apply κe.injective
    rw [MulEquiv.apply_symm_apply, hκe_apply]
    apply Subtype.ext
    rw [hκi, cocharacterEvalHom_map]
    change d.conj⁻¹ * x.val.val (E.incl xD) * E.proj (E.incl xD) • d.conj = _
    rw [DExtension.proj_incl, one_smul, hlam,
      mul_assoc, ← (Subgroup.mem_center_iff.mp (hcen ⟨_, rfl⟩)) d.conj, inv_mul_cancel_left,
      ← hcS]
    rfl
  let zS : {z // IsBasicCocycle E (𝟙 S.toGrp) z} :=
    ⟨⟨fun e => κe.symm (u e), fun v w => by
      change κe.symm (u (v * w)) = κe.symm (u v) * E.proj v • κe.symm (u w)
      rw [hu, map_mul, hsymm]⟩, by
        change IsLocallyConstant (fun e => κe.symm (u e))
        exact hulc.comp κe.symm, N, latticeMap cS lam,
      fun xD => by rw [basicTorus_id]; exact hincl xD⟩
  refine ⟨zS, fun e => ?_, ⟨N, lam, hincl⟩, ?_⟩
  · change (κ (κe.symm (u e))).val = _
    rw [← hκe_apply, MulEquiv.apply_symm_apply]
  · induction c using Quotient.inductionOn with
    | h r =>
    change RigidH1.mk W (mapRigidCocycle W κ hκσ hκZ r) = RigidH1.mk W (invariantCocycle hz hsurj d)
      at hc
    obtain ⟨a, ha⟩ := Quotient.exact hc
    refine Quotient.sound ⟨κe.symm a, fun w => ?_⟩
    change κe.symm (u (f w)) =
      (κe.symm a)⁻¹ * (r.val.val w ≫ 𝟙 _) * W.proj w • κe.symm a
    rw [Category.comp_id]
    apply κe.injective
    rw [map_mul, map_mul, map_inv, ← hsymm, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, hκe_apply]
    have haw := ha w
    change (invariantCocycle hz hsurj d).val.val w = a⁻¹ * κ (r.val.val w) * W.proj w • a at haw
    rw [← haw]
    apply Subtype.ext
    change d.conj⁻¹ * x.val.val (f w) * E.proj (f w) • d.conj =
      d.conj⁻¹ * t.cocycle.val.val w * W.proj w • d.conj
    rw [hx w, hf.proj w]

end Langlands.Endoscopy.Rigid
