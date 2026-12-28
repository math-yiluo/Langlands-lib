import Langlands.Stabilization.Geometric.CentralEllipticRows
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # Removing a central semisimple part from an extended elliptic label -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {C : CoefficientFamilies.{u,v,w,r} D} {Q : GlobalCentre G}
    {hT : Q.TranslationInvariant Z S T.space}

/-- Transport of source functionals in both directions. On the proper groups
only translations starting or ending over the unipotent part are needed. -/
structure CoefficientFamilies.CentralSources (C : CoefficientFamilies.{u,v,w,r} D)
    (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space) : Prop where
  orbital : ∀ (z : Q.BoundedQuotient Z S) (c : ζ.OrbitalClass S), D.orbital c ∈ D.Γunip →
    ∃ k : ℂ, ∀ f, D.invariant (D.orbital (Q.translateOrbital (Quotient.out z) c)) f =
      k * D.invariant (D.orbital c) (Q.classTranslate T hT z f)
  proper : ∀ (t : Q.boundedOutside S) x, x ∈ C.lowerEll → ∀ d,
    (C.proper.aux x.1).image x.2 = some d →
    (ζ.IsUnipotentPart S d.1 ∨ ζ.IsUnipotentPart S (Q.translatePart t d.1)) →
    ∃ y ∈ C.lowerEll, ∃ k : ℂ,
      (∀ e, (C.proper.aux y.1).image y.2 = some e → e.1 = Q.translatePart t d.1) ∧
      ∀ f g g', (C.proper.aux y.1).Match f g →
        (C.proper.aux x.1).Match (Q.translateTest T hT t f) g' →
        (C.proper.aux x.1).basis.endoscopic x.2.val g' =
          k * (C.proper.aux y.1).basis.endoscopic y.2.val g

theorem CoefficientFamilies.CentralSources.forward (H : C.CentralSources Q hT) :
    C.EllipticTransportInputs Q hT where
  orbital := H.orbital
  proper z x hx d hu hd := H.proper (Quotient.out z) x hx d hd (.inl hu)

namespace DistributionBasis.CentralNormalization

section Linear

variable {I J : Type*} {U W : Submodule ℂ (T.space →ₗ[ℂ] ℂ)}

private theorem proportional {ι : ζ.Part S → Type*}
    (B : ∀ p, Module.Basis (ι p) ℂ (D.U p)) (a b : Σ p, ι p) (hp : a.1 = b.1)
    (k : ℂ) (h : ∀ f, (B a.1 a.2).val f = k * (B b.1 b.2).val f) : a = b := by
  obtain ⟨p,i⟩ := a
  obtain ⟨q,j⟩ := b
  change p = q at hp
  subst q
  refine congrArg (Sigma.mk p) ((B p).linearIndependent.eq_of_smul_apply_eq_smul_apply
    1 k i j one_ne_zero ?_)
  rw [one_smul]
  exact Subtype.ext (LinearMap.ext h)

/-- Every label occurring in the expansion of a translated vector is itself
in the image. This does not require surjectivity of the map on labels. -/
private theorem coord_preimage (A : Module.Basis I ℂ U) (B : Module.Basis J ℂ W)
    (τ : T.space → T.space) (l : I → J) (hl : ∀ i f, (B (l i)).val f = (A i).val (τ f))
    (x : U) (y : W) (hxy : ∀ f, y.val f = x.val (τ f))
    (j : J) (hj : j ∈ (B.repr y).support) : ∃ i, l i = j := by
  let L := A.constr ℂ (fun i => B (l i))
  have hL : L x = y := by
    apply Subtype.ext
    ext f
    let ev := fun t : T.space => LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) t
    have h : ((ev f).comp W.subtype).comp L = (ev (τ f)).comp U.subtype := by
      apply A.ext
      intro i
      change (L (A i)).val f = (A i).val (τ f)
      rw [show L (A i) = B (l i) from A.constr_basis ℂ _ i,hl]
    exact (LinearMap.congr_fun h x).trans (hxy f).symm
  by_contra! hn
  have he : (B.coord j).comp L = 0 := by
    apply A.ext
    intro i
    change B.repr (L (A i)) j = 0
    rw [show L (A i) = B (l i) from A.constr_basis ℂ _ i]
    simp [hn i]
  apply Finsupp.mem_support_iff.mp hj
  rw [← hL]
  exact LinearMap.congr_fun he x

end Linear

variable (N : D.CentralNormalization Q hT) (z : Q.BoundedQuotient Z S)

private theorem inverse_preimage (a : D.Γ) (hu : a ∈ D.Γunip) (e : D.ΔE)
    (he : D.inverse (N.jordan.translate z a) e ≠ 0) :
    ∃ d ∈ D.ΔEunip, N.jordan.translateE z d = e ∧ D.inverse a d ≠ 0 := by
  obtain ⟨p,i⟩ := a
  have hp := (D.mem_Γunip_iff_part _).mp hu
  have ht : N.jordan.translate z ⟨p,i⟩ = ⟨_,(N.ordinary z p hp i).choose⟩ := by
    simp only [jordan,ordinaryLabel,dite_eq_left hu]
  have hm := Finsupp.mem_support_iff.mpr he
  rw [ht,DistributionBasis.inverse,Finsupp.support_embDomain] at hm
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm
  obtain ⟨k,rfl⟩ := coord_preimage (D.B p) (D.B (Q.translatePart (Quotient.out z) p))
    _ (fun k => (N.extended z p hp k).choose) (fun k => (N.extended z p hp k).choose_spec)
    (D.A p i) _ (N.ordinary z p hp i).choose_spec j hj
  have hd : (⟨p,k⟩ : D.ΔE) ∈ D.ΔEunip := hp
  refine ⟨⟨p,k⟩,hd,?_,?_⟩
  · simp only [jordan,extendedLabel,dite_eq_left hd]; rfl
  · rw [← N.inverse_entry z hp i k]
    simp only [jordan,extendedLabel,dite_eq_left hd]
    exact he

private theorem transfer_preimage (d : D.ΔE) (hu : d ∈ D.ΔEunip) (e : D.Γ)
    (he : D.transfer (N.jordan.translateE z d) e ≠ 0) :
    ∃ a ∈ D.Γunip, N.jordan.translate z a = e ∧ D.transfer d a ≠ 0 := by
  obtain ⟨p,j⟩ := d
  have hp : ζ.IsUnipotentPart S p := hu
  have ht : N.jordan.translateE z ⟨p,j⟩ = ⟨_,(N.extended z p hp j).choose⟩ := by
    simp only [jordan,extendedLabel,dite_eq_left hu]
  have hm := Finsupp.mem_support_iff.mpr he
  rw [ht,DistributionBasis.transfer,Finsupp.support_embDomain] at hm
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
  obtain ⟨k,rfl⟩ := coord_preimage (D.A p) (D.A (Q.translatePart (Quotient.out z) p))
    _ (fun k => (N.ordinary z p hp k).choose) (fun k => (N.ordinary z p hp k).choose_spec)
    (D.B p j) _ (N.extended z p hp j).choose_spec i hi
  have ha := (D.mem_Γunip_iff_part ⟨p,k⟩).mpr hp
  refine ⟨⟨p,k⟩,ha,?_,?_⟩
  · simp only [jordan,ordinaryLabel,dite_eq_left ha]; rfl
  · rw [← N.transfer_entry z hp j k]
    simp only [jordan,ordinaryLabel,dite_eq_left ha]
    exact he

variable (H : C.CentralSources Q hT) (P : C.proper.Matches)
    {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p)

include H hp in
theorem elliptic_preimage (b : D.Γ) (hb : b ∈ D.Γell)
    (h : b.1 = Q.translatePart (Quotient.out z) p) :
    ∃ a ∈ D.ΓellUnip, N.jordan.translate z a = b := by
  obtain ⟨c,hc,rfl⟩ := hb
  let t := Quotient.out z
  let e := Q.translateOrbital t⁻¹ c
  have he : Q.translateOrbital t e = c := (Q.translateOrbitalEquiv t).apply_symm_apply c
  have hp' : (D.orbital e).1 = p := by
    rw [Q.translateOrbital_part t⁻¹ D c,h,← Q.translatePart_mul,inv_mul_cancel,
      Q.translatePart_one]
  have hu := (D.mem_Γunip_iff_part (D.orbital e)).mpr (hp'.symm ▸ hp)
  refine ⟨_,⟨⟨e,Q.translate_globalElliptic t⁻¹ hc,rfl⟩,hu⟩,?_⟩
  obtain ⟨k,hk⟩ := H.orbital z e hu
  have hm : (D.orbital c).1 = (N.jordan.translate z (D.orbital e)).1 := by
    rw [N.translate_part z _ hu,hp',h]
  symm
  apply proportional (D := D) D.A _ _ hm k
  intro f
  change D.invariant (D.orbital c) f = k * D.invariant (N.jordan.translate z (D.orbital e)) f
  rw [N.jordan.invariant_translate z _ f hu]
  exact he ▸ hk f

include H P hp in
theorem proper_preimage {x : C.proper.Pair} (hx : x ∈ C.lowerEll)
    (e : D.ΔE) (hx' : (C.proper.aux x.1).image x.2 = some e)
    (h : e.1 = Q.translatePart (Quotient.out z) p) :
    ∃ d ∈ C.ΔEunip, N.jordan.translateE z d = e := by
  let t := Quotient.out z
  have hi : Q.translatePart t⁻¹ e.1 = p := by
    rw [h,← Q.translatePart_mul,inv_mul_cancel,Q.translatePart_one]
  obtain ⟨y,hy,k,hm,hk⟩ := H.proper t⁻¹ x hx e hx' (.inr (hi.symm ▸ hp))
  have hv (f : T.space) : D.endoscopic e f =
      k * (match (C.proper.aux y.1).image y.2 with
        | none => 0
        | some d => D.endoscopic d (Q.classTranslate T hT z f)) := by
    obtain ⟨g,hg⟩ := (P y.1).1.1 (Q.classTranslate T hT z f)
    have ht : Q.translateTest T hT t⁻¹ (Q.classTranslate T hT z f) = f := by
      have hu := GlobalCentre.translateTest_translateTest_inv hT t⁻¹ f
      rw [inv_inv] at hu
      exact hu
    obtain ⟨g',hg'⟩ := (P x.1).1.1 f
    have hv := hk _ g g' hg (by rw [ht]; exact hg')
    rw [(P x.1).2 _ _ hg' x.2,hx',(P y.1).2 _ _ hg y.2] at hv
    exact hv
  cases hy' : (C.proper.aux y.1).image y.2 with
  | none =>
    exfalso
    apply (D.B e.1).ne_zero e.2
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change D.endoscopic e f = 0
    rw [hv,hy']
    exact mul_zero _
  | some d =>
    have hd := (hm d hy').trans hi
    have hu : d ∈ D.ΔEunip := show ζ.IsUnipotentPart S d.1 from hd.symm ▸ hp
    refine ⟨d,⟨Or.inr ⟨y,hy,hy'⟩,hu⟩,?_⟩
    have hp' : e.1 = (N.jordan.translateE z d).1 := by
      rw [N.translateE_part z d hu,hd,h]
    symm
    apply proportional (D := D) D.B _ _ hp' k
    intro f
    change D.endoscopic e f = k * D.endoscopic (N.jordan.translateE z d) f
    rw [hv,hy',N.jordan.endoscopic_translateE z d f hu]

include H P hp in
theorem ΔEell_preimage (e : D.ΔE) (he : e ∈ C.ΔEell)
    (h : e.1 = Q.translatePart (Quotient.out z) p) :
    ∃ d ∈ C.ΔEunip, N.jordan.translateE z d = e := by
  rcases he with ⟨b,hb,hbe⟩ | ⟨x,hx,hxe⟩
  · have hpb := (transferRows D).2.1 b e (Finsupp.mem_support_iff.mpr hbe)
    obtain ⟨a,ha,rfl⟩ := N.elliptic_preimage z H hp b hb (hpb.symm.trans h)
    obtain ⟨d,hu,hd,had⟩ := N.inverse_preimage z a ha.2 e hbe
    exact ⟨d,⟨Or.inl ⟨a,ha.1,had⟩,hu⟩,hd⟩
  · exact N.proper_preimage z H P hp hx e hxe h

include H P hp in
theorem ΓEell_preimage (b : D.Γ) (hb : b ∈ C.ΓEell)
    (h : b.1 = Q.translatePart (Quotient.out z) p) :
    ∃ a ∈ C.ΓEunip, N.jordan.translate z a = b := by
  obtain ⟨e,he,heb⟩ := hb
  have hpe := (transferRows D).1 e b (Finsupp.mem_support_iff.mpr heb)
  obtain ⟨d,hd,rfl⟩ := N.ΔEell_preimage z H P hp e he (hpe.symm.trans h)
  obtain ⟨a,hu,ha,hda⟩ := N.transfer_preimage z d hd.2 b heb
  exact ⟨a,⟨⟨d,hd.1,hda⟩,hu⟩,ha⟩

include H P in
theorem translate_ΔEell_iff {d : D.ΔE} (hu : d ∈ D.ΔEunip) :
    N.jordan.translateE z d ∈ C.ΔEell ↔ d ∈ C.ΔEell := by
  refine ⟨fun h => ?_,fun h => N.translate_ΔEell z H.forward P d ⟨h,hu⟩⟩
  obtain ⟨e,he,h'⟩ := N.ΔEell_preimage z H P (p := d.1) hu _ h (N.translateE_part z d hu)
  exact (N.jordan.translateE_injective z z e d he.2 hu h').2 ▸ he.1

include H P in
theorem translate_ΓEell_iff {a : D.Γ} (hu : a ∈ D.Γunip) :
    N.jordan.translate z a ∈ C.ΓEell ↔ a ∈ C.ΓEell := by
  refine ⟨fun h => ?_,fun h => N.translate_ΓEell z H.forward P a ⟨h,hu⟩⟩
  have hp' := (D.mem_Γunip_iff_part a).mp hu
  obtain ⟨b,hb,h'⟩ := N.ΓEell_preimage z H P hp' _ h (N.translate_part z a hu)
  exact (N.jordan.translate_injective z z b a hb.2 hu h').2 ▸ hb.1

end DistributionBasis.CentralNormalization
end Langlands.Stabilization.Geometric
