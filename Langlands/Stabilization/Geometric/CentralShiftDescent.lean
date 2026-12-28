import Langlands.Stabilization.Geometric.CentralEllipticPreimages
import Langlands.Stabilization.Geometric.EllipticShiftRecursion
import Langlands.Stabilization.Geometric.Descent.Induction
import Langlands.Stabilization.Geometric.UnipotentComparison

/-! # Central shifts and the two descent identities at equal place sets -/

noncomputable section
open Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent GlobalCentralTorus.UnramifiedProduct

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Q : GlobalCentre G} {S : Finset (Place F)}

section Shifts

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T} {hT : Q.TranslationInvariant Z S T.space}

/-- Covariance only on the unipotent indices of the extended elliptic sets. -/
def CoefficientFamilies.ShiftCovariance (C : CoefficientFamilies.{u,v,w,r} D)
    (J : D.CentralJordan Q hT) : Prop :=
  ∀ z, (∀ a ∈ C.ΓEunip, C.aEll (J.translate z a) = C.aEll a ∧
    C.aEndEll (J.translate z a) = C.aEndEll a) ∧
    ∀ h, ∀ d ∈ C.ΔEunip, C.bEll h (J.translateE z d) = C.bEll h d

/-- The shift acts by the prescribed translation on parts over the identity,
and its action on tests inverts pullback by the same representative. -/
structure Descent.BasisTransport.Realizes (L : BasisTransport D D)
    (hT : Q.TranslationInvariant Z S T.space) (z : Q.BoundedQuotient Z S) : Prop where
  part : ∀ p, ζ.IsUnipotentPart S p → L.part p = Q.translatePart (Quotient.out z) p
  test : ∀ f, L.test (Q.classTranslate T hT z f) = f

namespace Descent.BasisTransport.Realizes

variable {L : BasisTransport D D} {z : Q.BoundedQuotient Z S}
    (W : L.Realizes hT z)
include W

theorem ordinary (a : D.Γ) (f : T.space) :
    D.invariant (L.invariant a) f = D.invariant a (Q.classTranslate T hT z f) := by
  have h := L.ordinary a.1 a.2 (Q.classTranslate T hT z f)
  rw [W.test] at h
  exact h

theorem extended (d : D.ΔE) (f : T.space) :
    D.endoscopic (L.endoscopic d) f = D.endoscopic d (Q.classTranslate T hT z f) := by
  have h := L.extended d.1 d.2 (Q.classTranslate T hT z f)
  rw [W.test] at h
  exact h

theorem invariant_eq (N : D.CentralNormalization Q hT) (a : D.Γ) (hu : a ∈ D.Γunip) :
    L.invariant a = N.jordan.translate z a := by
  have h : (L.invariant a).1 = (N.jordan.translate z a).1 :=
    (W.part _ ((D.mem_Γunip_iff_part a).mp hu)).trans (N.translate_part z a hu).symm
  have he (f) := (W.ordinary a f).trans (N.ordinary_apply z a hu f).symm
  change ∀ f, D.invariant (L.invariant a) f = D.invariant (N.jordan.translate z a) f at he
  generalize L.invariant a = b, N.jordan.translate z a = c at h he ⊢
  obtain ⟨p,i⟩ := b
  obtain ⟨r,j⟩ := c
  change p = r at h
  subst r
  exact congrArg (Sigma.mk p) ((D.A p).injective (Subtype.ext (LinearMap.ext he)))

theorem endoscopic_eq (N : D.CentralNormalization Q hT) (d : D.ΔE) (hu : d ∈ D.ΔEunip) :
    L.endoscopic d = N.jordan.translateE z d := by
  have h : (L.endoscopic d).1 = (N.jordan.translateE z d).1 :=
    (W.part d.1 hu).trans (N.translateE_part z d hu).symm
  have he (f) := (W.extended d f).trans (N.extended_apply z d hu f).symm
  change ∀ f, D.endoscopic (L.endoscopic d) f = D.endoscopic (N.jordan.translateE z d) f at he
  generalize L.endoscopic d = b, N.jordan.translateE z d = c at h he ⊢
  obtain ⟨p,i⟩ := b
  obtain ⟨r,j⟩ := c
  change p = r at h
  subst r
  exact congrArg (Sigma.mk p) ((D.B p).injective (Subtype.ext (LinearMap.ext he)))

end Descent.BasisTransport.Realizes

end Shifts

namespace CoefficientSystem.EllipticShifts

variable {M : CoefficientSystem.{u,v,w,r} F} {R : M.EllipticShifts}
    {i : ↥M.settings} {Q : GlobalCentre i.val.G}
    {hT : Q.TranslationInvariant i.val.Z i.val.V i.val.T.space}

def Realizes (R : M.EllipticShifts) (i : ↥M.settings) {Q : GlobalCentre i.val.G}
    (hT : Q.TranslationInvariant i.val.Z i.val.V i.val.T.space) : Prop :=
  ∀ z, ∃ L ∈ R.shifts i, L.Realizes hT z

variable (W : R.Realizes i hT)
include W

theorem Realizes.normalization : i.val.D.CentralNormalization Q hT where
  ordinary z p hp j := by
    obtain ⟨L,_,h⟩ := W z
    rw [← h.part p hp]
    exact ⟨L.gamma p j,h.ordinary ⟨p,j⟩⟩
  extended z p hp j := by
    obtain ⟨L,_,h⟩ := W z
    rw [← h.part p hp]
    exact ⟨L.delta p j,h.extended ⟨p,j⟩⟩

theorem Realizes.covariance {b : ∀ j, M.Lower j} (hb : M.IsSolution b) :
    (M.families i (b i)).ShiftCovariance W.normalization.jordan := by
  intro z
  obtain ⟨L,hL,h⟩ := W z
  obtain ⟨ha,he,hd⟩ := R.covariance hb i L hL
  constructor
  · intro a hu
    rw [← h.invariant_eq W.normalization a hu.2]
    exact ⟨ha a,he a⟩
  · intro hq d hu
    rw [← h.endoscopic_eq W.normalization d hu.2]
    exact hd hq d

end CoefficientSystem.EllipticShifts

section Descent

variable {Gq : GlobalKGroup F} {q : GlobalCentralExtension G Gq}
    {ζ : q.globalKernel.Character} {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T} {C : CoefficientFamilies.{u,v,w,r} D}
    {hT : Q.TranslationInvariant q.globalKernel S T.space}

/-- Bounded rational representatives of the ordinary central semisimple classes. -/
def Descent.BoundedOrigins (q : GlobalCentralExtension G Gq) {ζ : q.globalKernel.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D) (Q : GlobalCentre G) : Prop :=
  ∀ a ∈ C.ΓEell, D.admissibleΓ a → CentralΓ q D a →
    ∃ t : Q.boundedOutside S, ∃ j, (⟨j,Q.atIndices S j t.val⟩ : G.Points S) ∈ (D.semisimple a).val

namespace Descent.BoundedOrigins

variable (B : BoundedOrigins q C Q)
include B

/-- Inverting the chosen representative of the bounded quotient class leaves
only an element of the auxiliary torus. -/
theorem translated_part (a : D.Γ) (ha : a ∈ C.ΓEell) (had : D.admissibleΓ a)
    (hc : CentralΓ q D a) : ∃ z : Q.BoundedQuotient q.globalKernel S,
      ∃ p, ζ.IsUnipotentPart S p ∧ a.1 = Q.translatePart (Quotient.out z) p := by
  obtain ⟨t,j,hj⟩ := B a ha had hc
  let z : Q.BoundedQuotient q.globalKernel S := QuotientGroup.mk t
  let s := (Quotient.out z)⁻¹
  refine ⟨z,Q.translatePart s a.1,?_,?_⟩
  · refine ⟨_,Q.translateSS_mem_translatePart s (D.liesOver a),?_⟩
    have hm : Q.translatePoint S s.val ⟨j,Q.atIndices S j t.val⟩ ∈
        (Q.translateSS s (D.semisimple a)).val := Set.mem_image_of_mem _ hj
    apply (GlobalCentralTorus.isIdentityClass_iff_mem_range hm).mpr
    have hk : s * t ∈ Q.torusKernel q.globalKernel S :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' z)
    obtain ⟨c,hc'⟩ := hk j
    refine ⟨c,?_⟩
    rw [Subgroup.coe_mul, map_mul] at hc'
    exact hc'.symm
  · dsimp only [s]
    rw [← Q.translatePart_mul, mul_inv_cancel, Q.translatePart_one]

variable (N : D.CentralNormalization Q hT) (H : C.CentralSources Q hT) (P : C.proper.Matches)
include H P

theorem central (a : D.Γ) (ha : a ∈ C.ΓEell) (had : D.admissibleΓ a)
    (hc : CentralΓ q D a) : N.jordan.IsCentral a := by
  obtain ⟨z,p,hp,he⟩ := B.translated_part a ha had hc
  obtain ⟨b,hb,h⟩ := N.ΓEell_preimage z H P hp a ha he
  exact ⟨z,b,hb.2,h⟩

theorem centralE (d : D.ΔE) (hd : d ∈ C.ΔEell) (had : D.admissibleΔE d)
    (hc : CentralΔE q D d) : N.jordan.IsCentralE d := by
  have hn : (D.A d.1).repr (D.B d.1 d.2) ≠ 0 :=
    (EmbeddingLike.map_ne_zero_iff).mpr ((D.B d.1).ne_zero d.2)
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  let a : D.Γ := ⟨d.1,i⟩
  have hm : a ∈ (D.transfer d).support := by
    rw [DistributionBasis.transfer, Finsupp.support_embDomain]
    exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨z,p,hp,he⟩ := B.translated_part a ⟨d,hd,Finsupp.mem_support_iff.mp hm⟩
    (D.admissibleΓ_of_transfer had hm) (hc a hm)
  obtain ⟨e,he',h⟩ := N.ΔEell_preimage z H P hp d hd he
  exact ⟨z,e,he'.2,h⟩

end Descent.BoundedOrigins

private theorem indicator_eq (hC : C.EllipticInputs) (a : D.Γ) (f : D.Γ → ℂ)
    (h : a ∈ D.Γell → f a = C.aEll a) : D.Γell.indicator f a = C.aEll a := by
  by_cases he : a ∈ D.Γell
  · rw [Set.indicator_of_mem he, h he]
  · rw [Set.indicator_of_notMem he]
    exact (not_ne_iff.mp (fun hne => he (hC.1 a hne).1)).symm

variable [DecidableEq (Place F)]

/-- Assemble both descent laws using STF II Proposition 2.1 away from the
centre, and covariance of all three coefficient families at the centre. -/
theorem CoefficientFamilies.ShiftCovariance.descent (N : D.CentralNormalization Q hT)
    (K : C.ShiftCovariance N.jordan) (H : C.CentralSources Q hT) (P : C.proper.Matches)
    (hC : C.EllipticInputs) (B : BoundedOrigins q C Q) (hn : NoncentralComparison q C) :
    C.InvariantDescent N.jordan ∧ ∀ h, C.StableDescent N.jordan h := by
  have hi (a : D.Γ) := indicator_eq hC a _ (aEllS_emptyUnit D C a)
  constructor
  · refine ⟨fun z _ hu => (N.translate_ΓEell_iff z H P hu).mp,?_,?_⟩
    · intro a ha had h
      rw [aEndEllS_emptyUnit D C a ha, hi]
      exact hn.1 a ha had (fun hc => h (B.central N H P a ha had hc))
    · intro z a ha _
      have ht := (N.translate_ΓEell_iff z H P ha.2).mpr ha.1
      rw [aEndEllS_emptyUnit D C _ ht, hi, aEndUnipS_emptyUnit D C a ha,
        indicator_eq hC a _ (fun he => aUnipS_emptyUnit D C a ⟨he,ha.2⟩),
        ((K z).1 a ha).1, ((K z).1 a ha).2]
  · intro h
    refine ⟨fun z _ hu => (N.translate_ΔEell_iff z H P hu).mp,?_,?_⟩
    · intro d hd had hu ht
      rw [bEllS_emptyUnit D C h d hd]
      exact hn.2 h d hd had (fun hc => ht (B.centralE N H P d hd had hc)) (fun e => hu e.2)
    · intro z d hd _ _
      have ht := (N.translate_ΔEell_iff z H P hd.2).mpr hd.1
      rw [bEllS_emptyUnit D C h _ ht, bUnipS_emptyUnit D C h d hd, (K z).2 h d hd]

end Descent

end Langlands.Stabilization.Geometric
