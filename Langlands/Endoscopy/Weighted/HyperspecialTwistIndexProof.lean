import Langlands.Endoscopy.Weighted.HyperspecialTwistIndex
import Langlands.Endoscopy.Weighted.HyperspecialTwistModelProof
import Langlands.Endoscopy.Weighted.SurvivingTwistsProof
import Langlands.Endoscopy.Weighted.TransportedTwistProof
import Langlands.Endoscopy.Weighted.TwistCentralLiftsProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.Endoscopy.Weighted.HenselianFixedCosetReduction
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # Counting the twists that meet the twisted unit -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField TwistedConjugacy

universe u v w r

namespace HyperspecialTwistIndex

section Groups

variable {H : Type u} [Group H] {X : Type v} {Γ : Type w} [Group Γ]
  [MulDistribMulAction Γ H] {R : Type r} [Group R]

/-- Central representatives make the component quotient abelian. -/
private lemma component_map (τ : H →* H) (N : Subgroup H)
    (hfin : Finite (twistIsotropy τ N ⧸ N.subgroupOf (twistIsotropy τ N)))
    (hlift : ∀ a ∈ twistIsotropy τ N, ∃ z ∈ twistCenter τ, z⁻¹ * a ∈ N) :
    ∃ (C : Type u) (_ : CommGroup C), Finite C ∧
      ∃ q : twistIsotropy τ N →* C, Function.Surjective q ∧
        q.ker.map (twistIsotropy τ N).subtype = N := by
  let I := twistIsotropy τ N
  have hn : twistCenter τ ≤ Subgroup.normalizer N :=
    inf_le_left.trans (Subgroup.center_le_normalizer _)
  let : (N.subgroupOf I).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer hn
  let C := I ⧸ N.subgroupOf I
  let q : I →* C := QuotientGroup.mk' _
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hc (x y : C) : x * y = y * x := by
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨b, rfl⟩ := hq y
    obtain ⟨z, hz, hza⟩ := hlift a a.property
    let z' : I := ⟨z, (show twistCenter τ ≤ I from le_sup_left) hz⟩
    have he : q z' = q a := QuotientGroup.eq.mpr hza
    have hcomm : z' * b = b * z' :=
      Subtype.ext ((Subgroup.mem_center_iff.mp hz.1 b.val).symm)
    rw [← he, ← map_mul, hcomm, map_mul]
  let : CommGroup C := { (inferInstance : Group C) with mul_comm := hc }
  refine ⟨C, inferInstance, hfin, q, hq, ?_⟩
  change (QuotientGroup.mk' (N.subgroupOf I)).ker.map I.subtype = N
  rw [QuotientGroup.ker_mk', Subgroup.subgroupOf_map_subtype, inf_of_le_left]
  exact le_sup_right

/-- Transport a single component group to a conjugate pair of subgroups. -/
private lemma transport_map {C : Type u} [CommGroup C] {I N : Subgroup H}
    (q : I →* C) (hs : Function.Surjective q) (hk : q.ker.map I.subtype = N)
    (e : H ≃* H) :
    ∃ p : I.map e.toMonoidHom →* C, Function.Surjective p ∧
      p.ker.map (I.map e.toMonoidHom).subtype = N.map e.toMonoidHom := by
  let f := I.equivMapOfInjective e.toMonoidHom e.injective
  refine ⟨q.comp f.symm.toMonoidHom, hs.comp f.symm.surjective, ?_⟩
  rw [← hk, Subgroup.map_map]
  ext x
  rw [Subgroup.mem_map, Subgroup.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨f.symm b, hb, congrArg Subtype.val (f.apply_symm_apply b)⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨f b, ?_, rfl⟩
    change q (f.symm (f b)) = 1
    rw [f.symm_apply_apply]
    exact hb

private lemma coset_eq {B : TwistedSpace H X} {K : Subgroup H} {o ξ : X}
    (hξ : ξ ∈ twistedCoset B K o) : twistedCoset B K ξ = twistedCoset B K o := by
  obtain ⟨k, hk, rfl⟩ := hξ
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l * k, K.mul_mem hl hk, B.mul_left l k o⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l * k⁻¹, K.mul_mem hl (K.inv_mem hk), by
      change B.left (l * k⁻¹) (B.left k o) = B.left l o
      rw [← B.mul_left, inv_mul_cancel_right]⟩

private lemma coset_iff {B : TwistedSpace H X} {o ξ : X} {j : R →* H}
    {K : Subgroup H} {L : Subgroup R} (hL : L = K.comap j)
    (hξ : ξ ∈ twistedCoset B j.range o) :
    ξ ∈ twistedCoset B K o ↔ ξ ∈ twistedCoset B (L.map j) o := by
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hξ
  rw [hL]
  constructor
  · rintro ⟨k, hk, he⟩
    obtain rfl := (B.left_bijective o).injective he
    exact ⟨_, ⟨g, hk, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, he⟩
    exact ⟨_, hb, he⟩

private lemma fixed_mul {I : Subgroup H} {y g : H} (hy : y ∈ twistLocus Γ ⊤ I)
    (hg : g ∈ fixedGroup Γ H) : g * y ∈ twistLocus Γ ⊤ I := by
  refine ⟨Subgroup.mem_top _, fun σ => ?_⟩
  rw [smul_mul', hg σ, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact hy.2 σ

end Groups

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {M : IntegralModel ↥𝒪[F] F G} {X : Type v}
  {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma rational_map (hG : IsConnectedReductive G) :
    Function.Injective (twistRationalMap F G) ∧ (twistRationalMap F G).range =
      fixedGroup (SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine ⟨(GaloisPoint.extend_injective F (SeparableClosure F) G).comp
    (rationalCoeffEquiv F G).injective, ?_⟩
  ext g
  refine Iff.trans ?_ (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) G g)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rationalCoeffEquiv F G x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (rationalCoeffEquiv F G).surjective x
    exact ⟨y, rfl⟩

omit [CharZero F] in
private lemma isotropy_le (T : HyperspecialTwistData M B) : T.I ≤ B.centralizer T.base := by
  apply sup_le
  · intro z hz
    exact (B.mem_centralizer_iff_ad_eq T.base z).mpr hz.2
  · rintro _ ⟨x, rfl⟩
    apply (B.mem_centralizer_iff_ad_eq T.base _).mpr
    change (B.ad T.base).toMonoidHom _ = _
    rw [T.action, affinePointsTarget_apply, affinePointsTarget_apply,
      Category.assoc, ← Grp.comp_hom_hom, T.neutral.comp_eq]

private lemma components (hG : IsConnectedReductive G)
    (T : HyperspecialTwistData M B) :
    ∃ (C : Type u) (_ : CommGroup C), Finite C ∧
      ∃ q : T.I →* C, Function.Surjective q ∧ q.ker.map T.I.subtype = T.N := by
  obtain ⟨hfin, hlift⟩ := twistCentralLifts F G hG T.α (residueChar F) T.m (residueChar_prime F)
    T.pos T.tame T.power T.D T.i T.neutral
  unfold HyperspecialTwistData.I
  rw [T.action]
  refine component_map _ _ hfin ?_
  intro a ha
  obtain ⟨z, hz, _, hza⟩ := hlift a ha
  exact ⟨z, hz, hza⟩

/-- For an integral conjugate, transfer the quotient map and use that conjugate
as the origin of the unramified coset. -/
private lemma model_at
    (hG : IsConnectedReductive G) (hM : IsReductive M.group)
    [IsAffineHom G.X.hom] (hbound : WaldspurgerGroupBound F G)
    (T : HyperspecialTwistData M B) {C : Type u} [CommGroup C]
    (q : T.I →* C) (hs : Function.Surjective q) (hk : q.ker.map T.I.subtype = T.N)
    (a : G.affinePoints (CommAlgCat.of F (SeparableClosure F)))
    (ha : a ∈ twistLocus (SeparableClosure F ≃ₐ[F] SeparableClosure F) ⊤ T.I)
    (hu : B.conj a⁻¹ T.base ∈ twistedCoset B (unramifiedUnit M) T.origin)
    (hint : B.conj a⁻¹ T.base ∈ T.unit) :
    Nonempty (IntegralTwistModel (SeparableClosure F ≃ₐ[F] SeparableClosure F) B ⊤
      (T.I.map (MulAut.conj a).toMonoidHom) (T.N.map (MulAut.conj a).toMonoidHom)
      (unramifiedUnit M) (B.conj a⁻¹ T.base) (twistedCoset B (unramifiedUnit M) T.origin) C) := by
  obtain ⟨_, δ, hpow, hact, hext, ⟨D, i, hi⟩, hdesc⟩ :=
    transportedTwist F G hG M hM hbound T a ha
  obtain ⟨_, _, hN, hI⟩ := hdesc D i hi
  rw [hact] at hI
  have hp := transport_map q hs hk (MulAut.conj a)
  rw [← hI, ← hN] at hp
  obtain ⟨p, hsurj, hker⟩ := hp
  obtain ⟨P, _⟩ := hyperspecialTwistModel F G hG M hM hbound δ T.m T.pos T.tame
    hpow (hext hint) D i hi B _ hact p hsurj hker
  rw [← hI, ← hN, ← coset_eq hu]
  exact ⟨P⟩

end HyperspecialTwistIndex

open HyperspecialTwistIndex

set_option maxHeartbeats 800000 in
/-- The rational component index at every surviving twist counts all surviving classes. -/
theorem hyperspecialTwistIndex : HyperspecialTwistIndexStatement.{u,v,w} := by
  intro F _ _ _ _ _ G hG M hM hbound Γ A j X B T Y t ht survives
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨hinj, hj⟩ := rational_map hG
  change j.range = fixedGroup Γ (G.affinePoints A) at hj
  obtain ⟨_, hlangF⟩ := unramifiedUnitLang F
  have hK : M.integralPoints = (unramifiedUnit M).comap j := (hlangF G hG M hM).1
  let U := twistedCoset B (unramifiedUnit M) T.origin
  have htest (a : G.affinePoints A) (ha : a ∈ twistLocus Γ ⊤ T.I) :
      B.conj a⁻¹ T.base ∈ U ↔ B.conj a⁻¹ T.base ∈ T.unit :=
    coset_iff hK (transportedTwist F G hG M hM hbound T a ha).1
  have hsurv : (fun i => twistSurvives Γ B ⊤ T.base U (t i)) = survives := by
    funext i
    apply propext
    constructor
    · rintro ⟨g, hg, hu⟩
      exact ⟨g, hg, (htest _ (fixed_mul (ht.mem i) hg.2)).mp hu⟩
    · rintro ⟨g, hg, hu⟩
      exact ⟨g, hg, (htest _ (fixed_mul (ht.mem i) hg.2)).mpr hu⟩
  obtain ⟨C, _, hfin, q, hs, hk⟩ := components hG T
  have hcount := survivingTwists (C := C) B j ⊤ T.I T.N (unramifiedUnit M) T.base U t
    hinj hj le_top (isotropy_le T) le_top ht (fun a ha hu =>
      model_at hG hM hbound T q hs hk a ha hu ((htest a ha).mp hu))
  rw [hsurv] at hcount
  refine ⟨hcount.1, ?_, hcount.2⟩
  intro i
  constructor
  · rintro ⟨g, hg, hu⟩
    obtain ⟨x, rfl⟩ := hj.symm.le hg.2
    exact ⟨x, hu⟩
  · rintro ⟨x, hx⟩
    exact ⟨j x, ⟨Subgroup.mem_top _, hj.le ⟨x, rfl⟩⟩, hx⟩

end Langlands.Endoscopy.Weighted
