import Langlands.Endoscopy.Generic.LatticeQuotient
import Langlands.Endoscopy.Generic.TwistedLatticeProof
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Reduction of a compact chart modulo doubling -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure Filter Set HarmonicAnalysis
open scoped Pointwise _root_.Topology ENNReal
universe g
namespace LatticeQuotient

variable {F : Type} [NontriviallyNormedField F] [CharZero F]
  [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {X : Type} [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X]
  [ProperSpace X]

private theorem axis (A : AddSubgroup X) (hc : IsCompact (A : Set X)) (ho : IsOpen (A : Set X)) :
    ∃ (Z : AddSubgroup X), IsOpen (Z : Set X) ∧ Z ≤ A ∧
      (∀ x : X, x ∈ Z ↔ ∃ y ∈ A, y+y = x) ∧
      ∃ (R : Type) (_ : AddCommGroup R) (_ : Fintype R) (q : A →+ R),
        Function.Surjective q ∧ (∀ x : A, q x = 0 ↔ x.val ∈ Z) ∧
        (Fintype.card R : ℝ) * (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ) ^
          Module.finrank F X = 1 := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : IsModuleTopology F X := isModuleTopologyOfFiniteDimensional
  let a := Units.mk0 (2 : F) two_ne_zero
  let D : X ≃ₗ[F] X := LinearEquiv.smulOfUnit a
  have hd (x : X) : D x = x+x := two_smul F x
  let Z := A.map D.toLinearMap.toAddMonoidHom
  have hz : (Z : Set X) = D '' (A : Set X) := rfl
  have hz' (x : X) : x ∈ Z ↔ ∃ y ∈ A, y+y = x := by
    change x ∈ D '' (A : Set X) ↔ _
    simp only [mem_image,hd,SetLike.mem_coe]
  have hza : Z ≤ A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (hz' x).mp hx
    exact A.add_mem hy hy
  have hzo : IsOpen (Z : Set X) := D.toContinuousLinearEquiv.isOpenMap _ ho
  let N := Z.addSubgroupOf A
  have hno : IsOpen (N : Set A) := hzo.preimage continuous_subtype_val
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let : DiscreteTopology (A ⧸ N) := QuotientAddGroup.discreteTopology hno
  let : Finite (A ⧸ N) := finite_of_compact_of_discrete
  let : Fintype (A ⧸ N) := Fintype.ofFinite _
  let : N.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  refine ⟨Z,hzo,hza,hz',A ⧸ N,inferInstance,inferInstance,QuotientAddGroup.mk' N,
    QuotientAddGroup.mk'_surjective N,fun x => QuotientAddGroup.eq_zero_iff x,?_⟩
  let μ : Measure X := addHaar
  have he : MeasurableEmbedding A.subtype := ho.isOpenEmbedding_subtypeVal.measurableEmbedding
  let : (μ.comap A.subtype).IsAddLeftInvariant := IsAddLeftInvariant.comap μ he
  have hi := N.index_mul_measure hno.measurableSet (μ.comap A.subtype)
  have hZ : A.subtype '' (N : Set A) = (Z : Set X) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hza hx⟩,hx,rfl⟩
  have hA : A.subtype '' (univ : Set A) = (A : Set X) := by ext; simp
  rw [he.comap_apply,he.comap_apply,hZ,hA,AddSubgroup.index,Nat.card_eq_fintype_card] at hi
  have hdet : D.det = a ^ Module.finrank F X := by
    have hD : D.toLinearMap = (2 : F) • (LinearMap.id : X →ₗ[F] X) := rfl
    apply Units.ext
    rw [LinearEquiv.coe_det,hD,LinearMap.det_smul,LinearMap.det_id,mul_one,
      Units.val_pow_eq_pow_val]
    rfl
  have hv := congrArg (fun β : Measure X => β (A : Set X)) (map_linearEquiv_addHaar μ D.symm)
  change μ.map D.symm (A : Set X) = (_ • μ) (A : Set X) at hv
  have hcont : Continuous D.symm := D.symm.toContinuousLinearEquiv.continuous
  rw [Measure.map_apply hcont.measurable hc.measurableSet,
    LinearEquiv.det_symm, map_inv,
    show (distribHaarChar F D.det⁻¹)⁻¹ = distribHaarChar F D.det by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul,inv_mul_cancel,map_one], Measure.smul_apply,
    show D.symm ⁻¹' (A : Set X) = D '' (A : Set X) from
      (D.toEquiv.image_eq_preimage_symm _).symm, ← hz,hdet,map_pow] at hv
  rw [hv] at hi
  have ht := congrArg ENNReal.toReal hi
  simp only [ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.coe_toReal,NNReal.coe_pow] at ht
  have hn := ENNReal.toReal_pos (ho.measure_pos μ ⟨0,A.zero_mem⟩).ne' hc.measure_lt_top.ne
  apply mul_right_cancel₀ hn.ne'
  rw [mul_assoc,one_mul]
  exact ht

end LatticeQuotient

open LatticeQuotient in
set_option maxHeartbeats 1200000 in
theorem latticeQuotient : LatticeQuotientStatement.{g} := by
  intro F _ _ _ _ _ X Y T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ _ _ μ _ θ e
    A B C t d he hθ ha ha' hb hb' hc hc' ht hd L D m δ
  obtain ⟨U,hu,hua,hu',R,_,_,r,hr,hr',hi⟩ := axis (F := F) A ha ha'
  obtain ⟨V,hv,hvb,hv',S,_,_,s,hs,hs',_⟩ := axis (F := F) B hb hb'
  let Λ := (A.prod B).prod C
  let Z := (U.prod V).prod C
  have hΛ : IsCompact (Λ : Set ((X × Y) × T)) := (ha.prod hb).prod hc
  have ho : IsOpen (Λ : Set ((X × Y) × T)) := (ha'.prod hb').prod hc'
  have hz : IsOpen (Z : Set ((X × Y) × T)) := (hu.prod hv).prod hc'
  have hle : Z ≤ Λ := fun _ h => ⟨⟨hua h.1.1,hvb h.1.2⟩,h.2⟩
  have heq : D '' L = (Z : Set ((X × Y) × T)) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨(hu' _).mpr ⟨_,hx.1.1,rfl⟩,(hv' _).mpr ⟨_,hx.1.2,rfl⟩⟩,hx.2⟩
    · intro hp
      obtain ⟨x,hx,ex⟩ := (hu' _).mp hp.1.1
      obtain ⟨y,hy,ey⟩ := (hv' _).mp hp.1.2
      exact ⟨((x,y),p.2),⟨⟨hx,hy⟩,hp.2⟩,Prod.ext (Prod.ext ex ey) rfl⟩
  have hmain := twistedLattice μ θ e Λ t he hθ hΛ ho (fun _ hp => ⟨hp.1,C.zero_mem⟩) ht
  filter_upwards [hmain,TwistedLattice.shrink hΛ ht (e.open_source.mem_nhds he.1),
    TwistedLattice.error he Λ Z hΛ hz ht] with n h hsour herr
  obtain ⟨J,K,hJ,hK,hJc,hKc,hKJ,hvol,hfix,_,hdef⟩ := h
  refine ⟨J,K,hJ,hK,hJc,hKc,hKJ,hvol,hfix,hdef,?_⟩
  change (K : Set G) = e '' (t n • (D '' L)) at hK
  rw [heq] at hK
  have hx (g : J) : ∃ a ∈ Λ, e (t n • a) = g.val := by
    have hg : g.val ∈ (J : Set G) := g.property
    rw [hJ] at hg
    obtain ⟨_,⟨a,ha,rfl⟩,hh⟩ := hg
    exact ⟨a,ha,hh⟩
  choose x hx' hx using hx
  have hsrc (a) (ha : a ∈ Λ) : t n • a ∈ e.source := hsour ⟨a,ha,rfl⟩
  have hxval (g : J) (a) (ha : a ∈ Λ) (h : e (t n • a) = g.val) : x g = a :=
    (MulAction.injective (t n)) (e.injOn (hsrc _ (hx' _)) (hsrc _ ha) ((hx g).trans h.symm))
  have hm (g h : J) : x (g*h) - (x g + x h) ∈ Z := by
    have hh := (herr (t n • x g) ⟨_,hx' g,rfl⟩ (t n • x h) ⟨_,hx' h,rfl⟩).2
    rw [hx,hx,← show e (t n • x (g*h)) = g.val * h.val from hx (g*h),
      e.left_inv (hsrc _ (hx' _)),← smul_add,← smul_sub,mem_smul_set_iff_inv_smul_mem,
      inv_smul_smul] at hh
    exact hh
  let X₁ := fun g : J => (⟨(x g).1.1,(hx' g).1.1⟩ : A)
  let Y₁ := fun g : J => (⟨(x g).1.2,(hx' g).1.2⟩ : B)
  let w := fun g : J => (Multiplicative.ofAdd (r (X₁ g)),Multiplicative.ofAdd (s (Y₁ g)))
  have hw (g h : J) : w (g*h) = w g * w h := by
    apply Prod.ext
    · change Multiplicative.ofAdd (r (X₁ (g*h))) =
        Multiplicative.ofAdd (r (X₁ g) + r (X₁ h))
      rw [← map_add]
      exact congrArg Multiplicative.ofAdd (sub_eq_zero.mp ((map_sub r _ _).symm.trans
        ((hr' (X₁ (g*h) - (X₁ g + X₁ h))).mpr (hm g h).1.1)))
    · change Multiplicative.ofAdd (s (Y₁ (g*h))) =
        Multiplicative.ofAdd (s (Y₁ g) + s (Y₁ h))
      rw [← map_add]
      exact congrArg Multiplicative.ofAdd (sub_eq_zero.mp ((map_sub s _ _).symm.trans
        ((hs' (Y₁ (g*h) - (Y₁ g + Y₁ h))).mpr (hm g h).1.2)))
  let p := MonoidHom.mk' w hw
  have lift (u : A) (v : B) : ∃ g : J, g.val = e (t n • ((u.val,v.val),0)) ∧
      p g = (Multiplicative.ofAdd (r u),Multiplicative.ofAdd (s v)) := by
    let a : (X × Y) × T := ((u.val,v.val),0)
    have ha : a ∈ Λ := ⟨⟨u.property,v.property⟩,C.zero_mem⟩
    have ha' : e (t n • a) ∈ (J : Set G) := by
      rw [hJ]
      exact ⟨_,⟨_,ha,rfl⟩,rfl⟩
    let g : J := ⟨e (t n • a),ha'⟩
    have hg := hxval g a ha rfl
    have hu : X₁ g = u := Subtype.ext (congrArg (fun z => z.1.1) hg)
    have hv : Y₁ g = v := Subtype.ext (congrArg (fun z => z.1.2) hg)
    refine ⟨g,rfl,?_⟩
    change w g = _
    simp only [w,hu,hv]
  refine ⟨Multiplicative R,Multiplicative S,inferInstance,inferInstance,inferInstance,
    inferInstance,p,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    obtain ⟨u,hu⟩ := hr i.toAdd
    obtain ⟨v,hv⟩ := hs j.toAdd
    obtain ⟨g,_,h⟩ := lift u v
    exact ⟨g,by rw [h,hu,hv]; rfl⟩
  · intro g
    have hk : g.val ∈ (K : Set G) ↔ x g ∈ Z := by
      rw [hK]
      constructor
      · rintro ⟨_,⟨a,ha,rfl⟩,h⟩
        rwa [hxval g a (hle ha) h]
      · exact fun h => ⟨_,⟨_,h,rfl⟩,hx g⟩
    rw [show g.val ∈ K ↔ x g ∈ Z from hk]
    constructor
    · intro h
      have hu : r (X₁ g) = 0 := congrArg (fun z => Multiplicative.toAdd z.1) h
      have hv : s (Y₁ g) = 0 := congrArg (fun z => Multiplicative.toAdd z.2) h
      exact ⟨⟨(hr' _).mp hu,(hs' _).mp hv⟩,(hx' g).2⟩
    · intro h
      change w g = _
      have hu := (hr' (X₁ g)).mpr h.1.1
      have hv := (hs' (Y₁ g)).mpr h.1.2
      unfold w
      rw [hu,hv]
      rfl
  · intro i
    obtain ⟨u,hu⟩ := hr i.toAdd
    obtain ⟨g,hg,h⟩ := lift u 0
    exact ⟨g,u.val,u.property,hg,by rw [h,hu,map_zero]; rfl⟩
  · intro j
    obtain ⟨v,hv⟩ := hs j.toAdd
    obtain ⟨g,hg,h⟩ := lift 0 v
    exact ⟨g,v.val,v.property,hg,by rw [h,hv,map_zero]; rfl⟩
  · rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative R ≃ R)]
    change (Fintype.card R : ℝ) ^ 2 * (m ^ Module.finrank F (X × Y)) = m ^ d
    rw [Module.finrank_prod,hd,pow_add,pow_add,← mul_assoc,← mul_assoc, sq,
      mul_assoc (Fintype.card R : ℝ) _ (m ^ Module.finrank F X)]
    change (Fintype.card R : ℝ) * m ^ Module.finrank F X = 1 at hi
    rw [hi,mul_one,hi,one_mul]

end Langlands.Endoscopy.Generic
