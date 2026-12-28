import Langlands.Stabilization.Geometric.CentralJordanBasis
import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple
import Langlands.Stabilization.Geometric.Descent.SplitEllipticity
import Langlands.Stabilization.Geometric.Descent.EllipticQuotient
import Langlands.GroupScheme.IdentityComponent.Transport

/-! # Central translation of elliptic orbits and the two change-of-basis rows -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

theorem Centre.elliptic_mul {k : Type u} [Field k] [CharZero k] {M : MultipleGroup k}
    (Q : Centre M) (i : M.Index) (z : rationalPoints Q.Z.toGrp)
    {s : (M.component i).points} (hs : (M.component i).Elliptic s) :
    (M.component i).Elliptic (Q.onPoints i z * s) := by
  apply (elliptic_iff_isElliptic _ _ (Q.semisimple_mul i z hs.1)).mpr
  let A := fullCentralizer (M.component i).reductive (Q.onPoints i z * s)
  let B := fullCentralizer (M.component i).reductive s
  have ha : (M.component i).G.pointCentralizer s |>.IsRepresentedBy A.hom := by
    rw [← Q.pointCentralizer_mul i z s]
    exact A.represents
  have h : CentralCocharactersIn (neutralι (M.component i).reductive s) :=
    (elliptic_iff_isElliptic _ _ hs.1).mp hs
  have ht := h.iso (ha.identityComponentIso B.represents)
  unfold neutralι at ht
  rw [ha.identityComponentIso_hom_comp B.represents] at ht
  exact ht

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

namespace GlobalCentre

variable (Q : GlobalCentre G)

theorem boundedOutside_mul (z : Q.boundedOutside S) (i : G.Index)
    {x : (G.component i).points} (hx : G.BoundedOutside S i x) :
    G.BoundedOutside S i (Q.onPoints i z.val * x) := by
  intro v hv
  apply (Component.isBoundedPoint_iff _ _).mp
  rw [map_mul, ← Q.atComponent_index]
  exact Component.IsBoundedPoint.mul_of_commute
    ((Q.localCentre v).commute_onPoints _ _ _) (z.property v hv _)
    ((Component.isBoundedPoint_iff _ _).mpr (hx v hv))

theorem translate_globalElliptic (z : Q.boundedOutside S) {c : ζ.OrbitalClass S}
    (hc : GlobalCentralTorus.IsGlobalElliptic G S c.val) :
    GlobalCentralTorus.IsGlobalElliptic G S (Q.translateOrbital z c).val := by
  obtain ⟨i,x,s,hx,hs,hm,hb⟩ := hc
  refine ⟨i,_,_,Q.toCentre.hasSemisimplePart_mul i z.val hx,
    Q.toCentre.elliptic_mul i z.val hs,⟨_,hm,?_⟩,Q.boundedOutside_mul z i hb⟩
  simp only [translatePoint, Q.atIndices_indices, map_mul]

theorem translateOrbital_part (z : Q.boundedOutside S) (D : DistributionBasis ζ S T)
    (c : ζ.OrbitalClass S) :
    (D.orbital (Q.translateOrbital z c)).1 = Q.translatePart z (D.orbital c).1 := by
  have he : D.semisimple (D.orbital (Q.translateOrbital z c)) =
      Q.translateSS z (D.semisimple (D.orbital c)) :=
    Subtype.ext ((D.orbitalPart (Q.translateOrbital z c)).unique
      (Q.translate_hasSemisimpleClass z (D.orbitalPart c)))
  apply GlobalCentralTorus.Character.part_eq_of_mem (D.liesOver _)
  rw [he]
  exact Q.translateSS_mem_translatePart z (D.liesOver _)

end GlobalCentre

/-- Compatibility of the orbital normalizations and of the *source* stable
forms on proper groups with multiplication by bounded central representatives.
The translated proper pair may a priori have zero transfer. -/
structure CoefficientFamilies.EllipticTransportInputs (C : CoefficientFamilies.{u,v,w,r} D)
    (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space) : Prop where
  orbital : ∀ (z : Q.BoundedQuotient Z S) (c : ζ.OrbitalClass S), D.orbital c ∈ D.Γunip →
    ∃ k : ℂ, ∀ f, D.invariant (D.orbital (Q.translateOrbital (Quotient.out z) c)) f =
      k * D.invariant (D.orbital c) (Q.classTranslate T hT z f)
  proper : ∀ (z : Q.BoundedQuotient Z S) x, x ∈ C.lowerEll → ∀ d ∈ D.ΔEunip,
    (C.proper.aux x.1).image x.2 = some d →
    ∃ y ∈ C.lowerEll, ∃ k : ℂ,
      (∀ e, (C.proper.aux y.1).image y.2 = some e →
        e.1 = Q.translatePart (Quotient.out z) d.1) ∧
      ∀ f g g', (C.proper.aux y.1).Match f g →
        (C.proper.aux x.1).Match (Q.classTranslate T hT z f) g' →
        (C.proper.aux x.1).basis.endoscopic x.2.val g' =
          k * (C.proper.aux y.1).basis.endoscopic y.2.val g

namespace DistributionBasis.CentralNormalization

variable {Q : GlobalCentre G} {hT : Q.TranslationInvariant Z S T.space}
    (N : D.CentralNormalization Q hT)

section Linear

variable {I J : Type*} {U W : Submodule ℂ (T.space →ₗ[ℂ] ℂ)}

/-- A block of basis vectors is carried into a second basis.
The coordinates on the image agree even without surjectivity on labels. -/
private theorem coord_eq (A : Module.Basis I ℂ U) (B : Module.Basis J ℂ W)
    (τ : T.space → T.space) (hs : Function.Surjective τ)
    (l : I → J) (hl : ∀ i f, (B (l i)).val f = (A i).val (τ f))
    (x : U) (y : W) (hxy : ∀ f, y.val f = x.val (τ f)) (i : I) :
    B.repr y (l i) = A.repr x i := by
  have hinj : Function.Injective l := by
    intro a b hab
    apply A.injective
    apply Subtype.ext
    ext f
    obtain ⟨g,rfl⟩ := hs f
    rw [← hl, ← hl, hab]
  let L := A.constr ℂ (fun j => B (l j))
  have hL : L x = y := by
    apply Subtype.ext
    ext f
    let ev := fun t : T.space => LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) t
    have h : ((ev f).comp W.subtype).comp L = (ev (τ f)).comp U.subtype := by
      apply A.ext
      intro j
      change (L (A j)).val f = (A j).val (τ f)
      rw [show L (A j) = B (l j) from A.constr_basis ℂ _ j]
      exact hl j f
    exact (LinearMap.congr_fun h x).trans (hxy f).symm
  have he : (B.coord (l i)).comp L = A.coord i := by
    apply A.ext
    intro j
    change B.repr (L (A j)) (l i) = A.repr (A j) i
    rw [show L (A j) = B (l j) from A.constr_basis ℂ _ j]
    simp only [Module.Basis.repr_self,Finsupp.single_apply,hinj.eq_iff]
  rw [← hL]
  exact LinearMap.congr_fun he x

private theorem label_eq (A : Module.Basis I ℂ U) (a b : I) (c : ℂ)
    (h : ∀ f, (A a).val f = c * (A b).val f) : a = b := by
  have he : A a = c • A b := Subtype.ext (LinearMap.ext h)
  by_contra hn
  have e := congrArg (fun y => A.repr y a) he
  simp [hn] at e

end Linear

private theorem ordinary_eq {a b : D.Γ} (hp : a.1 = b.1) (k : ℂ)
    (h : ∀ f, D.invariant a f = k * D.invariant b f) : a = b := by
  obtain ⟨p,i⟩ := a
  obtain ⟨q,j⟩ := b
  change p = q at hp
  subst q
  exact congrArg (Sigma.mk p) (label_eq (D.A p) i j k h)

private theorem extended_eq {a b : D.ΔE} (hp : a.1 = b.1) (k : ℂ)
    (h : ∀ f, D.endoscopic a f = k * D.endoscopic b f) : a = b := by
  obtain ⟨p,i⟩ := a
  obtain ⟨q,j⟩ := b
  change p = q at hp
  subst q
  exact congrArg (Sigma.mk p) (label_eq (D.B p) i j k h)

variable (z : Q.BoundedQuotient Z S)

private theorem onto_tests : Function.Surjective (Q.classTranslate T hT z) :=
  fun f => ⟨_,GlobalCentre.classTranslate_translateTest_inv hT z f⟩

theorem translate_part (a : D.Γ) (h : a ∈ D.Γunip) :
    (N.jordan.translate z a).1 = Q.translatePart (Quotient.out z) a.1 := by
  simp only [jordan,ordinaryLabel,dite_eq_left h]

theorem translateE_part (d : D.ΔE) (h : d ∈ D.ΔEunip) :
    (N.jordan.translateE z d).1 = Q.translatePart (Quotient.out z) d.1 := by
  simp only [jordan,extendedLabel,dite_eq_left h]

private theorem ordinary_mk {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p) (i : D.gamma p) :
    N.jordan.translate z ⟨p,i⟩ = ⟨_,(N.ordinary z p hp i).choose⟩ := by
  have hi := (D.mem_Γunip_iff_part ⟨p,i⟩).mpr hp
  simp only [jordan,ordinaryLabel,dite_eq_left hi]

private theorem extended_mk {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p) (j : D.delta p) :
    N.jordan.translateE z ⟨p,j⟩ = ⟨_,(N.extended z p hp j).choose⟩ := by
  have hj : (⟨p,j⟩ : D.ΔE) ∈ D.ΔEunip := hp
  simp only [jordan,extendedLabel,dite_eq_left hj]

theorem transfer_entry {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p)
    (j : D.delta p) (i : D.gamma p) :
    D.transfer (N.jordan.translateE z ⟨p,j⟩) (N.jordan.translate z ⟨p,i⟩) =
      D.transfer ⟨p,j⟩ ⟨p,i⟩ := by
  rw [N.extended_mk z hp, N.ordinary_mk z hp]
  have he (q : ζ.Part S) (a : D.delta q) (b : D.gamma q) :
      D.transfer ⟨q,a⟩ ⟨q,b⟩ = (D.A q).repr (D.B q a) b :=
    Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk q) _ b
  rw [he,he]
  exact coord_eq _ _ _ (onto_tests (hT := hT) z) (fun a => (N.ordinary z p hp a).choose)
    (fun a => (N.ordinary z p hp a).choose_spec) _ _ (N.extended z p hp j).choose_spec i

theorem inverse_entry {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p)
    (i : D.gamma p) (j : D.delta p) :
    D.inverse (N.jordan.translate z ⟨p,i⟩) (N.jordan.translateE z ⟨p,j⟩) =
      D.inverse ⟨p,i⟩ ⟨p,j⟩ := by
  rw [N.ordinary_mk z hp, N.extended_mk z hp]
  have he (q : ζ.Part S) (a : D.gamma q) (b : D.delta q) :
      D.inverse ⟨q,a⟩ ⟨q,b⟩ = (D.B q).repr (D.A q a) b :=
    Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk q) _ b
  rw [he,he]
  exact coord_eq _ _ _ (onto_tests (hT := hT) z) (fun a => (N.extended z p hp a).choose)
    (fun a => (N.extended z p hp a).choose_spec) _ _ (N.ordinary z p hp i).choose_spec j

variable {C : CoefficientFamilies.{u,v,w,r} D}
    (H : C.EllipticTransportInputs Q hT) (P : C.proper.Matches)

include H in
theorem translate_ell {a : D.Γ} (ha : a ∈ D.Γell) (hu : a ∈ D.Γunip) :
    N.jordan.translate z a ∈ D.Γell := by
  obtain ⟨c,hc,rfl⟩ := ha
  refine ⟨_,Q.translate_globalElliptic (Quotient.out z) hc,?_⟩
  obtain ⟨k,hk⟩ := H.orbital z c hu
  refine ordinary_eq ((Q.translateOrbital_part _ D c).trans
    (N.translate_part z _ hu).symm) k ?_
  intro f
  rw [N.jordan.invariant_translate z _ f hu]
  exact hk f

include H P in
theorem translate_proper {x : C.proper.Pair} (hx : x ∈ C.lowerEll)
    {d : D.ΔE} (hu : d ∈ D.ΔEunip) (hd : (C.proper.aux x.1).image x.2 = some d) :
    ∃ y ∈ C.lowerEll, (C.proper.aux y.1).image y.2 = some (N.jordan.translateE z d) := by
  obtain ⟨y,hy,k,hpart,hk⟩ := H.proper z x hx d hu hd
  refine ⟨y,hy,?_⟩
  have h (f : T.space) : D.endoscopic (N.jordan.translateE z d) f =
      k * (match (C.proper.aux y.1).image y.2 with
        | none => 0
        | some e => D.endoscopic e f) := by
    obtain ⟨g,hg⟩ := (P y.1).1.1 f
    obtain ⟨g',hg'⟩ := (P x.1).1.1 (Q.classTranslate T hT z f)
    have he := hk f g g' hg hg'
    rw [(P x.1).2 _ _ hg' x.2,hd,(P y.1).2 _ _ hg y.2] at he
    rw [N.jordan.endoscopic_translateE z d f hu]
    exact he
  cases he : (C.proper.aux y.1).image y.2 with
  | none =>
    let a := N.jordan.translateE z d
    exfalso
    apply (D.B a.1).ne_zero a.2
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change D.endoscopic (N.jordan.translateE z d) f = 0
    rw [h,he]
    exact mul_zero _
  | some e =>
    have hp := (N.translateE_part z d hu).trans (hpart e he).symm
    apply congrArg some
    symm
    apply extended_eq hp k
    intro f
    rw [h,he]

include H P in
theorem translate_ΔEell (d : D.ΔE) (hd : d ∈ C.ΔEunip) :
    N.jordan.translateE z d ∈ C.ΔEell := by
  obtain ⟨hell,hu⟩ := hd
  rcases hell with ⟨a,ha,h⟩ | ⟨x,hx,he⟩
  · have hm := Finsupp.mem_support_iff.mpr h
    rw [DistributionBasis.inverse, Finsupp.support_embDomain] at hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hm
    have hp : ζ.IsUnipotentPart S a.1 := hu
    left
    refine ⟨_,N.translate_ell z H ha ((D.mem_Γunip_iff_part a).mpr hp),?_⟩
    exact (N.inverse_entry z hp a.2 j).symm ▸ h
  · exact Or.inr (N.translate_proper z H P hx hu he)

include H P in
theorem translate_ΓEell (a : D.Γ) (ha : a ∈ C.ΓEunip) :
    N.jordan.translate z a ∈ C.ΓEell := by
  obtain ⟨⟨d,hd,h⟩,hu⟩ := ha
  have hm := Finsupp.mem_support_iff.mpr h
  rw [DistributionBasis.transfer, Finsupp.support_embDomain] at hm
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hm
  have hp : ζ.IsUnipotentPart S d.1 := (D.mem_Γunip_iff_part _).mp hu
  refine ⟨_,N.translate_ΔEell z H P d ⟨hd,hp⟩,?_⟩
  exact (N.transfer_entry z hp d.2 i).symm ▸ h

end DistributionBasis.CentralNormalization
end Langlands.Stabilization.Geometric
