import Langlands.Stabilization.Geometric.RationalUnipotentOrbit
import Langlands.Stabilization.Geometric.UnipotentOrbitProof
import Langlands.Stabilization.Geometric.RationalTorusFibreProof

/-! # Central normalization on the rational unipotent fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
  {T : GeometricTests ζ S}

/-- Transport the compact subgroups witnessing boundedness to the adelic
coefficient model used for the outside levels. -/
theorem GlobalKGroup.BoundedOutside.descent {i : G.Index} {x : (G.component i).points}
    (hx : G.BoundedOutside S i x) : Descent.BoundedOutside S x := by
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  intro v hv
  let := ((G.localGroup v).component ((G.localization v).index i)).pointTopology
  obtain ⟨K, hK, hmem⟩ := hx v hv
  exact ⟨K.map ((G.localization v).component i).toPlacePoints,
    hK.image (ComponentLocalization.continuous_toPlacePoints _),
    _, hmem, ComponentLocalization.toPlacePoints_onPoints _ x⟩

namespace Descent

theorem conjugatesOutside_centralUnit_iff
    {A : GroupScheme (Spec (CommRingCat.of F))}
    {B : CommGroupScheme (Spec (CommRingCat.of F))}
    {e : B.toGrp ⟶ A} (he : IsCentral e) {K : Levels A} {z : rationalPoints B.toGrp}
    (hz : z ∈ centralUnits S e K) (x : rationalPoints A) (g : AdelicGroupPoints F A) :
    ConjugatesOutside S K (rationalPoints.map e z * x) g ↔ ConjugatesOutside S K x g := by
  unfold ConjugatesOutside
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have hm : localSection (rationalPoints.map e z * x) v =
      localSection (rationalPoints.map e z) v * localSection x v := by
    simp only [localSection, map_mul]
  rw [hm, ← mul_assoc, ← (localSection_commute he z v _).eq, mul_assoc, mul_assoc,
    (K v).mul_mem_cancel_left (hz v hv), mul_assoc]

namespace RationalOrbit

variable (a : RationalOrbit ζ S)

theorem unipotent_normalize_iff (z : rationalPoints Z.Z.toGrp) :
    (G.component a.i).Unipotent ((rationalPoints.map (Z.embed a.i) z)⁻¹ * a.x) ↔
      rationalPoints.map (Z.embed a.i) z = a.s := by
  constructor
  · intro hu
    apply Component.HasSemisimplePart.unique _ a.jordan
    exact ⟨Z.toCentralTorus.semisimple_embed a.i z, _, hu,
      commute_of_mem_center (Z.central a.i _ z) _, (mul_inv_cancel_left _ _).symm⟩
  · intro hz
    obtain ⟨_, y, hy, _, he⟩ := a.jordan
    rwa [hz, he, inv_mul_cancel_left]

theorem centralUnit_of_embed {z : rationalPoints Z.Z.toGrp}
    (hz : rationalPoints.map (Z.embed a.i) z = a.s)
    {K : Levels (G.component a.i).G} (hK : HyperspecialOutside S K) :
    z ∈ centralUnits S (Z.embed a.i) K := by
  let := (G.component a.i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component a.i).G.X.hom
  rw [mem_centralUnits_iff_bounded (Z.central a.i) a.arch hK, hz]
  exact a.boundedSS.descent

/-- A rational translation preserving a conjugacy class preserves the
conjugacy class of its semisimple part. -/
theorem classStabilizer_le_semisimple :
    classStabilizer (Z.central a.i) a.x ≤ classStabilizer (Z.central a.i) a.s := by
  intro z hz
  rw [mem_classStabilizer, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hz ⊢
  obtain ⟨g, hg⟩ := hz
  have h := a.jordan.conj g
  rw [MulAut.conj_apply, hg] at h
  exact ⟨g, h.unique (Z.toCentralTorus.hasSemisimplePart_embed a.i z a.jordan)⟩

end RationalOrbit
end Descent

private theorem unipotent_mem_translate_iff (D : DistributionBasis ζ S T) {j : G.Indices S}
    {x y : G.ComponentPoints S j}
    (hx : ∀ v : S, ((G.localGroup v.val).component (j v)).Unipotent (x v))
    (hy : ∀ v : S, ((G.localGroup v.val).component (j v)).Unipotent (y v)) (t : Z.Points S) :
    (⟨j, y⟩ : G.Points S) ∈ Z.orbit (Z.domain S) j (Z.embedAt S j t * x) ↔
      ∃ h : Z.domain S j, y = MulAut.conj h.val x := by
  constructor
  · rintro ⟨w, h, he⟩
    have e : y = Z.embedAt S j w * MulAut.conj h.val (Z.embedAt S j t * x) :=
      eq_of_heq (Sigma.mk.inj he).2
    rw [map_mul, Z.conj_embedAt, ← mul_assoc, ← map_mul] at e
    have ht := ((unipotentOrbit D).2 j x hx (w * t) h.val).mp (by rw [← e]; exact hy)
    rw [ht, map_one, one_mul] at e
    exact ⟨h, e⟩
  · rintro ⟨h, rfl⟩
    refine ⟨t⁻¹, h, ?_⟩
    rw [map_mul, Z.conj_embedAt, map_inv, inv_mul_cancel_left]

theorem rationalUnipotentOrbit : RationalUnipotentOrbitStatement.{u} := by
  intro F _ _ G Z ζ S T D a K hK
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  have hS : S.Nonempty := ⟨_, a.arch w⟩
  have hf := rationalTorusFibre hS a.i a.s a.semisimpleClass a.mem_semisimpleClass
  have hid : D.orbital a.orbitalClass ∈ D.Γunip ↔
      Z.IsIdentityClass (Z.domain S) a.semisimpleClass.val := by
    change Z.IsIdentityClass (Z.domain S) (D.semisimple _).val ↔ _
    rw [a.semisimple_orbital D]
  refine ⟨?_, ?_, ?_⟩
  · rw [hid, hf.1]
    constructor
    · rintro ⟨z, hz, huniq⟩
      exact ⟨⟨z, a.centralUnit_of_embed hz hK⟩, (a.unipotent_normalize_iff z).mpr hz,
        fun t ht => Subtype.ext (huniq t.val ((a.unipotent_normalize_iff _).mp ht))⟩
    · rintro ⟨z, hz, _⟩
      have he := (a.unipotent_normalize_iff _).mp hz
      exact ⟨z.val, he, fun t ht => Z.toCentralTorus.embed_injective a.i (ht.trans he.symm)⟩
  · intro ha
    exact bot_unique (a.classStabilizer_le_semisimple.trans_eq (hf.2.2 (hid.mp ha)))
  · intro z hu
    have he := (a.unipotent_normalize_iff z).mp hu
    have hz := a.centralUnit_of_embed he hK
    let u := (rationalPoints.map (Z.embed a.i) z)⁻¹ * a.x
    have hprod : rationalPoints.map (Z.embed a.i) z * u = a.x := mul_inv_cancel_left _ _
    have hlocal : G.rationalAt S a.i u =
        (G.rationalAt S a.i a.s)⁻¹ * G.rationalAt S a.i a.x := by
      rw [show u = a.s⁻¹ * a.x by rw [← he], map_mul, map_inv]
    have hunip : ∀ v : S,
        ((G.localGroup v.val).component (G.indices S a.i v)).Unipotent
          (G.rationalAt S a.i u v) := by
      intro v
      obtain ⟨_, y, hy, _, e⟩ := a.atPlaces v
      rw [hlocal, Pi.mul_apply, Pi.inv_apply, e, inv_mul_cancel_left]
      exact hy
    refine ⟨he, hz, ?_, ?_, hunip, ?_⟩
    · intro g
      have h := conjugatesOutside_centralUnit_iff (Z.central a.i) hz u g
      rw [hprod] at h
      exact h
    · change G.rationalAt S a.i u ∈ _
      rw [hlocal]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Z.rationalAt_mem_domain a.arch a.boundedSS))
        (Z.rationalAt_mem_domain a.arch a.bounded)
    · intro y hy
      have h := unipotent_mem_translate_iff D hunip hy (Z.rationalAt S z)
      rw [Z.embedAt_rationalAt, ← map_mul, hprod] at h
      exact h

end Langlands.Stabilization.Geometric
