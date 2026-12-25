import Langlands.Endoscopy.MW.TorusLevi
import Langlands.Endoscopy.MW.ParabolicDescentProof
import Langlands.GroupScheme.Rational.GenericTorusCocharacter
import Langlands.GroupScheme.Rational.DynamicSemistandardIntersectionModels
import Langlands.GroupScheme.Rational.AffineGeometricUnipotentRadical
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof

/-! # Recovering a twisted Levi space from a split torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SubgroupFunctor

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
local notation "𝕊" => Spec (CommRingCat.of F)

set_option backward.isDefEq.respectTransparency false

namespace ParabolicPair

theorem exists_of_cocharacter (hG : IsConnectedReductive G) (χ : (Gm 𝕊).toGrp ⟶ G) :
    ∃ A : ParabolicPair G, (Dynamic.parabolic χ).IsRepresentedBy A.i ∧
      range A.m = Dynamic.centralizer χ := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let d := Dynamic.affineDecompositionModel χ
  have hp := (parabolicDynamic F G hG d.parabolic d.parabolicHom d.parabolic_closed).mpr
    ⟨χ, d.parabolic_rep.2⟩
  have hm := dynamicCentralizerReductive F G hG χ d.levi (d.leviHom ≫ d.parabolicHom)
    (d.levi_closed.comp d.parabolic_closed) d.levi_rep
  have hu := dynamicGeometricUnipotentRadical F G hG χ d.parabolic d.unipotent
    d.parabolicHom d.unipotentHom d.parabolic_rep d.unipotent_rep
  have hl := Dynamic.isRationalLeviSubgroup_of_geometricUnipotentRadical
    d.parabolic_rep d.levi_rep d.unipotent_rep d.leviHom d.unipotentHom rfl rfl hm hu
  exact ⟨⟨hG, d.parabolic, d.levi, d.parabolicHom, d.leviHom, hp, hl⟩,
    d.parabolic_rep, d.levi_rep.2⟩

private theorem orbit_conj {U : Over 𝕊} (χ ψ : (Gm 𝕊).toGrp ⟶ G)
    (z x : U ⟶ G.X)
    (hz : (fst U (Gm 𝕊).X ≫ z) * (snd U (Gm 𝕊).X ≫ χ.hom.hom) *
      (fst U (Gm 𝕊).X ≫ z)⁻¹ = snd U (Gm 𝕊).X ≫ ψ.hom.hom) :
    Dynamic.orbit ψ (z * x * z⁻¹) =
      (fst U (Gm 𝕊).X ≫ z) * Dynamic.orbit χ x * (fst U (Gm 𝕊).X ≫ z)⁻¹ := by
  simp only [Dynamic.orbit, MonObj.comp_mul, GrpObj.comp_inv, ← hz]
  group

private theorem parabolic_conj {U : Over 𝕊} (χ ψ : (Gm 𝕊).toGrp ⟶ G)
    (z x : U ⟶ G.X)
    (hz : (fst U (Gm 𝕊).X ≫ z) * (snd U (Gm 𝕊).X ≫ χ.hom.hom) *
      (fst U (Gm 𝕊).X ≫ z)⁻¹ = snd U (Gm 𝕊).X ≫ ψ.hom.hom)
    (hx : x ∈ (Dynamic.parabolic χ).carrier U) :
    z * x * z⁻¹ ∈ (Dynamic.parabolic ψ).carrier U := by
  obtain ⟨e, he⟩ := (Dynamic.mem_parabolic χ).mp hx
  let b := fst U (AffineLine.scheme 𝕊) ≫ z
  refine (Dynamic.mem_parabolic ψ).mpr ⟨b * e * b⁻¹, ?_⟩
  unfold Dynamic.IsOrbitExtension at he ⊢
  simp only [b, MonObj.comp_mul, GrpObj.comp_inv, whiskerLeft_fst_assoc, he,
    orbit_conj χ ψ z x hz]

theorem normalizes_of_fixed {U : Over 𝕊} {z : U ⟶ G.X} (χ : (Gm 𝕊).toGrp ⟶ G)
    (hz : z ∈ twistedCentralizer θ χ U) :
    z ∈ twistedNormalizer θ (Dynamic.parabolic χ) U ∧
      z ∈ twistedNormalizer θ (Dynamic.centralizer χ) U := by
  have h (V : Over 𝕊) (a : V ⟶ U) :
      (fst V (Gm 𝕊).X ≫ a ≫ z) * (snd V (Gm 𝕊).X ≫ (χ ≫ θ.hom).hom.hom) *
        (fst V (Gm 𝕊).X ≫ a ≫ z)⁻¹ = snd V (Gm 𝕊).X ≫ χ.hom.hom := by
    simpa only [Grp.comp_hom_hom, Category.assoc] using
      hz _ (fst V (Gm 𝕊).X ≫ a) (snd V (Gm 𝕊).X)
  constructor
  · intro V a x
    conv_rhs => rw [Dynamic.parabolic_eq_comap_of_iso χ θ, mem_comap]
    refine ⟨fun hx => ?_, parabolic_conj _ _ _ _ (h V a)⟩
    have h' : (fst V (Gm 𝕊).X ≫ (a ≫ z)⁻¹) * (snd V (Gm 𝕊).X ≫ χ.hom.hom) *
        (fst V (Gm 𝕊).X ≫ (a ≫ z)⁻¹)⁻¹ = snd V (Gm 𝕊).X ≫ (χ ≫ θ.hom).hom.hom := by
      rw [GrpObj.comp_inv, ← h V a]
      group
    simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using
      parabolic_conj _ _ _ _ h' hx
  · intro V a x
    conv_rhs => rw [Dynamic.centralizer_eq_comap_of_iso χ θ, mem_comap]
    rw [Dynamic.mem_centralizer, Dynamic.mem_centralizer, orbit_conj _ _ _ _ (h V a),
      MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, mul_left_inj, mul_right_inj]

end ParabolicPair

open CategoryTheory.Limits

private theorem fix_of_commute {K : Type*} [Group K] {s b y t : K}
    (hb : b * y * b⁻¹ = t) (h : Commute (s * b⁻¹) t) : s * y * s⁻¹ = t := by
  change s * b⁻¹ * t = t * (s * b⁻¹) at h
  rw [← mul_inv_eq_iff_eq_mul, ← hb, mul_inv_rev, inv_inv] at h
  rw [← hb]
  simpa only [mul_assoc, inv_mul_cancel_left] using h

/-- Compare two points of the joint normalizer after passage to the
algebraic closure. Their ratio belongs to the ordinary centralizer. -/
theorem LeviSpace.twistedCentralizer_eq {T : CommGroupScheme 𝕊} {i : T.toGrp ⟶ G}
    (A : LeviSpace θ) (hM : range A.m = torusCentralizer i)
    (hsub : ∀ U : Over 𝕊, twistedCentralizer θ i U ⊆ A.leviPoints θ U)
    (h : (twistedCentralizer θ i (Over.mk (toAlgebraicClosure F))).Nonempty)
    (U : Over 𝕊) : twistedCentralizer θ i U = A.leviPoints θ U := by
  obtain ⟨z, hz⟩ := h
  refine Set.Subset.antisymm (hsub U) ?_
  intro p hp V a x
  let d := toAlgebraicClosure F
  let B := (Over.pullback d).obj V
  let W := (Over.map d).obj B
  let b : W ⟶ V := Over.homMk (pullback.fst V.hom d) pullback.condition
  let c : W ⟶ Over.mk d := Over.homMk B.hom (by simp [W])
  have : EffectiveEpi b.left := by
    change EffectiveEpi (pullback.fst V.hom d)
    infer_instance
  have hm : ((b ≫ a) ≫ p) * (c ≫ z)⁻¹ ∈ (torusCentralizer i).carrier W := by
    rw [← hM]
    have hu := (range A.m).comp_mem (b ≫ a) ((A.levi_iff A.origin p).mp hp)
    have hv := (range A.m).comp_mem c ((A.levi_iff A.origin z).mp (hsub _ hz))
    rw [MonObj.comp_mul, GrpObj.comp_inv, constantPoint_naturality] at hu hv
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
      mul_mem hu (inv_mem hv)
  have hcomm := (mem_torusCentralizer i).mp hm W (𝟙 _) (b ≫ x)
  rw [Category.id_comp] at hcomm
  apply Over.OverMorphism.ext
  apply (cancel_epi b.left).mp
  suffices b ≫ ((a ≫ p) * ((x ≫ i.hom.hom) ≫ θ.hom.hom.hom) * (a ≫ p)⁻¹) =
      b ≫ x ≫ i.hom.hom from congrArg (fun f => f.left) this
  simpa only [Category.assoc, MonObj.comp_mul, GrpObj.comp_inv] using
    fix_of_commute (hz W c (b ≫ x)) hcomm

theorem torusLevi : TorusLeviStatement.{u} := by
  intro F _ G hG θ T hT i h
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨ν, hν⟩ := hT.exists_cocharacter_centralizer i
  obtain ⟨P, hp, hm⟩ := ParabolicPair.exists_of_cocharacter hG (CommGroupScheme.groupHom ν ≫ i)
  have hsub (U : Over (Spec (CommRingCat.of F))) :
      twistedCentralizer θ i U ⊆ P.leviPoints θ U := by
    intro z hz
    unfold ParabolicPair.leviPoints ParabolicPair.parabolicPoints
    rw [hp.2, hm]
    apply ParabolicPair.normalizes_of_fixed
    intro V a t
    simpa only [Grp.comp_hom_hom, Category.assoc] using
      hz V a (t ≫ (CommGroupScheme.groupHom ν).hom.hom)
  obtain ⟨z, hz⟩ := h
  obtain ⟨o⟩ := (P.geometric_origin (θ := θ)).mp ⟨z, (hsub _ hz).1⟩
  let A : LeviSpace θ := ⟨P, o⟩
  exact ⟨ν, A, hp, hν, hm.trans hν, A.twistedCentralizer_eq (hm.trans hν) hsub ⟨z, hz⟩⟩

end Langlands.Endoscopy.MW
