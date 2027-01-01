import Langlands.Endoscopy.CoTempered.MixedAllField
import Langlands.Endoscopy.CoTempered.StarFieldProof
import Langlands.Endoscopy.CoTempered.MixedKeyNames
import Langlands.Endoscopy.Parameter.ParityChangeBasisProof

/-! # Field realizations and the two ordered comparisons -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllField
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.FiniteRepresentation _root_.Matrix
open scoped Classical
universe u g r i o w t v k a l uc ul n m z
set_option maxHeartbeats 4200000

/-- The full Arthur character detects the dimension as well as the class. -/
private theorem class_of_trace (ss : CompleteReducibilityStatement.{u})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n : ℕ}
    (ρ : ARep nonarchimedean (weilSubgroup F E) m)
    (τ : ARep nonarchimedean (weilSubgroup F E) n)
    (h : ∀ w d a, trace (ρ.val ((w,d),a)).val = trace (τ.val ((w,d),a)).val) :
    (⟨_,aClassOf ρ⟩ : ECR.SizedArthur F E) = ⟨_,aClassOf τ⟩ := by
  have hd := h 1 1 1
  rw [trace_at_one, trace_at_one] at hd
  have e : m = n := by exact_mod_cast hd
  subst n
  have he : (matrixObject ρ.val).representation.character =
      (matrixObject τ.val).representation.character := by
    funext z
    change LinearMap.trace ℂ _ (toLin' (ρ.val z).val) = LinearMap.trace ℂ _ (toLin' (τ.val z).val)
    rw [trace_toLin'_eq, trace_toLin'_eq]
    exact h z.1.1 z.1.2 z.2
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    ((ss F E _).2 ρ) ((ss F E _).2 τ) he
  let Q : ComplexGL m := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  apply congrArg (Sigma.mk m : AClass nonarchimedean (weilSubgroup F E) m → ECR.SizedArthur F E)
  refine Quotient.sound ⟨Q, fun z => ?_⟩
  change Q * ρ.val z = τ.val z * Q
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin Q = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (f.isIntertwining' z)

section
variable {G : Type u} [Group G] [TopologicalSpace G]
private theorem parity_of_class (D : ConjugationData G) {N N' : ℕ}
    {X : ARep nonarchimedean G N} {Y : ARep nonarchimedean G N'}
    (h : (⟨N,aClassOf X⟩ : Σ d, AClass nonarchimedean G d) = ⟨N',aClassOf Y⟩)
    (ε : ℂ) (hy : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) Y.val ε) :
    HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) X.val ε := by
  have he : N = N' := congrArg Sigma.fst h
  subst N'
  have hc : aClassOf X = aClassOf Y := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨Q,hQ⟩ := Quotient.exact hc
  change ∀ z, Q * X.val z = Y.val z * Q at hQ
  have heq : Y.val = changeBasis X.val Q := by
    ext1 z
    change Y.val z = Q * X.val z * Q⁻¹
    rw [hQ z, mul_inv_cancel_right]
  rw [heq] at hy
  exact ((parityChangeBasis _ _ _ X.val Q).2.1 ε).mp hy
end

section
variable {V : Type t} [Group V] [TopologicalSpace V]
private theorem twisted_trace {m n : ℕ} (P : ARep nonarchimedean V m)
    (Q : ARep nonarchimedean V n) (χ : V →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ)))
    (h : (⟨_,aClassOf Q⟩ : Σ k, AClass nonarchimedean V k) =
      ⟨_, twistAClass χ hc (aClassOf P)⟩) (w : V) (d a : SL₂) :
    Matrix.trace (Q.val ((w,d),a)).val = (χ w : ℂ) * Matrix.trace (P.val ((w,d),a)).val := by
  have e : n = m := congrArg Sigma.fst h
  subst n
  have he : aClassOf (twistA χ hc P) = aClassOf Q := eq_of_heq (Sigma.mk.inj h).2.symm
  obtain ⟨u, hu⟩ := Quotient.exact he
  have hq : Q.val ((w,d),a) = u * (twistA χ hc P).val ((w,d),a) * u⁻¹ := by
    rw [hu, mul_inv_cancel_right]
  rw [hq, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]
  change Matrix.trace (GeneralLinearGroup.scalar _ (χ w) * P.val ((w,d),a)).val = _
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul, Matrix.trace_smul, smul_eq_mul]

private theorem ordinary_weil {B : PacketTable.{t,v,k,i,g,r,o} (W := V) none}
    (O : B.OrdinaryCatalog) (G : Index (Quadratic V)) (h : G.extension = none) (w : G.Weil) :
    ground G w = O.models.weil G h w := by
  cases G with
  | unitary => cases h
  | _ => rfl

variable {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {H : StarPlace.{u,t} V} (M : StarFieldModels H B)

/-- The character is independent of the block, including its conjugate duality law. -/
private theorem twist (ss : CompleteReducibilityStatement.{u}) (x : Key K)
    (h : Realization M) (η : B.C.U →* ℂˣ) (hη : B.C.character η)
    (hs : ∀ z, η (B.C.conjugate z) = (η z)⁻¹) :
    ∃ (χ : (weilSubgroup H.F H.E) →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ))),
      (∀ w, χ ((weilAction H.lift).c w) = (χ w)⁻¹) ∧
      ∀ b, (⟨_,aClassOf (M.rep (B.C.twist η b))⟩ : ECR.SizedArthur H.F H.E) =
        ⟨_,twistAClass χ hc (aClassOf (M.rep b))⟩ := by
  cases K with
  | some q =>
    obtain ⟨s,R,hl,hr⟩ := h
    let χ := R.pull.character η hη
    have hc := (finite_selfDual_character χ s.action s.norm_action
      (R.pull.selfDual η hη hs)).isCompact.closure
    refine ⟨χ,hc,?_,?_⟩
    · intro w
      rw [hl]
      change η (R.pull.toUnits (s.action w)) = (η (R.pull.toUnits w))⁻¹
      rw [R.pull.action, hs]
    · intro b
      rw [hr, hr]
      exact R.twist η hη hs b
  | none =>
    obtain ⟨hl,⟨O⟩⟩ := h
    let f : weilSubgroup H.F H.E →* V :=
      H.base.symm.toMonoidHom.comp (weilSubgroup H.F H.E).subtype
    have hf : Continuous f := H.base.symm.continuous.comp continuous_subtype_val
    let χ : weilSubgroup H.F H.E →ₜ* ℂˣ :=
      ⟨(η.comp O.toUnits).comp f, (O.continuous η hη).comp hf⟩
    have hχ (w) : χ w = (χ w)⁻¹ := by
      change η (O.toUnits (f w)) = (η (O.toUnits (f w)))⁻¹
      simpa only [O.fixed] using hs (O.toUnits (f w))
    have hc := (finite_selfDual_character χ (MulEquiv.refl _) (fun _ => rfl)
      (fun w => (map_inv χ w).trans (hχ w).symm)).isCompact.closure
    refine ⟨χ,hc,?_,?_⟩
    · rw [hl]
      exact hχ
    have ht (b : B.C.Block) (w d a) :
        trace ((M.rep b).val ((w,d),a)).val = trace ((O.rep b).val ((f w,d),a)).val := by
      obtain ⟨z,rfl⟩ := (M.models.weil x.G x.field_eq).surjective w
      have he : f (M.models.weil x.G x.field_eq z) = O.models.weil x.G x.field_eq z := by
        change H.base.symm (M.models.weil x.G x.field_eq z).val = _
        rw [M.agrees, H.base.symm_apply_apply, ordinary_weil O x.G x.field_eq]
      rw [← M.at_key, he]
      simpa only [MulEquiv.symm_apply_apply] using
        O.models.trace x.G x.field_eq b (O.models.weil x.G x.field_eq z) d a
    intro b
    obtain ⟨ξ,hξ,hfξ,he⟩ := O.twist η hη hs b
    refine class_of_trace ss _ (twistA χ hc (M.rep b)) ?_
    intro w d a
    rw [ht, twisted_trace _ _ _ _ he, twisted_trace (M.rep b) (twistA χ hc (M.rep b)) χ hc rfl,
      ht]
    have heq : ξ (f w) = χ w := DFunLike.congr_fun hfξ (f w)
    rw [heq]

private theorem side_twist (ss : CompleteReducibilityStatement.{u}) (h : Realization M)
    {y : Key K} {N : Multiset B.C.Block} (q : B.Side y N) :
    MixedAllCatalog.TwistAt M N q.factor.eta := by
  obtain ⟨χ,hc,hd,ht⟩ := twist M ss y h q.factor.eta q.factor.isCharacter q.factor.selfDual
  exact ⟨χ,hc,hd,fun b _ => ht b⟩

/-- The field model and the given coordinates agree after projection to the
ground Weil group. Thus a comparison at one key determines the full class. -/
private theorem class_at_key (ss : CompleteReducibilityStatement.{u})
    {A : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup A.F}
    (x : Key K) (e : StarCoordinates A x.G base) (M : StarFieldModels (A.place base) B)
    (b : B.C.Block) {n : ℕ} (Y : ARep nonarchimedean (weilSubgroup A.F A.E) n)
    (h : ∀ w d a, trace ((B.block x.G x.field_eq b).val ((w,d),a)).val =
      trace (Y.val ((e.move w,d),a)).val) :
    (⟨_,aClassOf (M.rep b)⟩ : ECR.SizedArthur A.F A.E) = ⟨_,aClassOf Y⟩ := by
  refine class_of_trace ss _ _ ?_
  intro w d a
  obtain ⟨z,rfl⟩ := e.move.surjective w
  have he : M.models.weil x.G x.field_eq z = e.move z :=
    Subtype.ext ((M.agrees x z).trans (e.agrees z).symm)
  have ht := (M.at_key x b z d a).symm.trans (h z d a)
  rw [he] at ht
  exact ht

end

/-- Field comparison gives the common character and all the parity and class
identifications needed by the two ordered charted families. -/
theorem allField : AllFieldStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,m,z} := by
  intro ss catalog hK V _ _ K L G Λ S W _ ok c C dual hρ hg I P T M h
  constructor
  · intro η hη hs
    obtain ⟨χ,hc,_,ht⟩ := twist M ss c.key h η hη hs
    exact ⟨χ.toMonoidHom, fun b => ⟨χ,hc,rfl,ht b⟩⟩
  intro U A line hline good align X E R d
  have hgl := class_at_key ss c.key c.T.field M (c.pres.gl c.T.j) c.X.D.factors.gl c.T.gl
  have hold (j) := class_at_key ss c.pres.residual c.T.field₀ M
    (((L.table K).P c.pres.residual).block j) (c.blocks.block j).A (c.blocks.identifies j)
  let y := ((L.table K).P c.key).group
  have sides := catalog hK T M A line hline d.ctx d.lift U.J
  refine ⟨{
    ctx := d.ctx
    lift := d.lift
    classes := d.classes
    classes_dual := d.classes_dual
    classes_block := d.weights.trans (congrArg
      (fun Z : ECR.SizedArthur c.X.D.factors.F c.X.D.factors.E => infinitesimalClasses Z.2) hgl)
    parity := M.sign y
    oldParity := fun j => parity_of_class (weilAction c.X.D.factors.lift) (hold j).symm _
      ((M.good y _).mp (by
        rw [← c.pres.keeps]
        exact ((L.table K).P c.key).good _))
    glParity := parity_of_class (weilAction c.X.D.factors.lift) hgl.symm _ ((M.good y _).mp good)
    τ := R.rep
    trivial := R.trivial
    constituent := ?_
    mixed := d.mixed
    rows := d.rows
    matching := d.matching
    zero := d.zero
    pos := ?_
    neg := ?_ }⟩
  · obtain ⟨j,hj⟩ := MixedKeys.label_of_mem (c := c) ⟨C.d,C.mem C.d le_rfl C.dt rfl⟩
    rw [← hj]
    exact (R.realizes j).class_eq
  · intro s h₀ h₁ hpos
    obtain ⟨t,charts⟩ := d.pos s h₀ h₁ hpos
    exact (sides s).1 (align.pos s).group ⟨side_twist M ss h _,t,charts⟩
  · intro s h₀ h₁ hneg z hz
    obtain ⟨t,charts⟩ := d.neg s h₀ h₁ hneg hz
    exact (sides s).2 (align.neg s).group ⟨side_twist M ss h _,t,charts⟩

end Langlands.Endoscopy.CoTempered.MixedAllField
