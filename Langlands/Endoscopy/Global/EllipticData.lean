import Langlands.Endoscopy.Global.Image
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Stabilization.Conventions.Hyperspecial

/-! # Relevance, ramification and the sets `E(G)`, `E_ell(G)` and `E_ell(G,V)` -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

/-- The inertia subgroup of the absolute Galois group of the completion `F_v` at a finite
place `v`. -/
def inertia (v : FinitePlace F) : Subgroup (Field.absoluteGaloisGroup (AtPlace F (.inr v))) :=
  letI : ValuativeRel (FiniteCompletion F v) := FiniteCompletion.valuativeRel v
  letI : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  Langlands.LocalGalois.absoluteInertia (FiniteCompletion F v)

/-- A group over the completion `F_v` at a finite place is unramified: quasi-split over `F_v`
and split over the maximal unramified extension. -/
def IsUnramifiedGroup (v : FinitePlace F)
    (H : GroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v))))) : Prop :=
  letI : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  letI : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  Stabilization.Conventions.groupUnramified H

namespace Setting

variable (S : Setting F)

/-- The set `V_ram(G)`: all archimedean places, and the finite places `v` at which some
component of the local K-group `G_v` is not unramified. -/
def ramified : Set (Place F) :=
  {w | Sum.elim (fun _ => True)
    (fun v => ∃ j, ¬ IsUnramifiedGroup v ((S.G.localGroup (.inr v)).component j).G) w}

/-- A finite set of places containing `V_ram(G)`. -/
def IsAdmissible (V : Finset (Place F)) : Prop :=
  S.ramified ⊆ (V : Set (Place F))

variable {S} in
theorem IsAdmissible.infinite_mem {V : Finset (Place F)} (h : S.IsAdmissible V)
    (w : InfinitePlace F) : (Sum.inl w : Place F) ∈ V :=
  h (show Sum.inl w ∈ S.ramified from trivial)

variable {S} in
theorem IsAdmissible.mono {V V' : Finset (Place F)} (h : S.IsAdmissible V) (hV : V ⊆ V') :
    S.IsAdmissible V' :=
  h.trans (Finset.coe_subset.mpr hV)

/-- The inertia subgroup of the local Weil-type group at a finite place: the inverse image of
the inertia subgroup of `Gal(F̄_v/F_v)`. -/
def weilInertia (v : FinitePlace F) : Subgroup (S.Wv (.inr v)) :=
  (inertia v).comap (S.localProjection (.inr v)).toMonoidHom

/-- The global datum `D` is unramified at the finite place `v`: every element `w` of the
inertia subgroup at `v` has a lift in `𝒢'` over the localization of `w` acting trivially on
`Ĝ'`. Equivalently, inertia at `v` acts on `Ĝ'` through `𝒢'` by inner automorphisms, so that
the based root datum of `G'` with its Galois action is unramified at `v`. -/
def IsUnramifiedAt (D : S.Datum) (v : FinitePlace F) : Prop :=
  ∀ w ∈ S.weilInertia v, ∃ g : ComplexGL S.L.untwisted.n,
    (g, S.localization (.inr v) w) ∈ D.datum.group ∧ ∀ y ∈ D.datum.dual, g * y * g⁻¹ = y

/-- The datum is unramified at every finite place outside `V`. -/
def IsUnramifiedOutside (D : S.Datum) (V : Finset (Place F)) : Prop :=
  ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → S.IsUnramifiedAt D v

variable {S} in
theorem IsUnramifiedOutside.mono {D : S.Datum} {V V' : Finset (Place F)}
    (h : S.IsUnramifiedOutside D V) (hV : V ⊆ V') : S.IsUnramifiedOutside D V' :=
  fun v hv => h v (fun hv' => hv (hV hv'))

/-- The global central cocycle of a datum becomes a coboundary at every place
(Kottwitz–Shelstad (2.1.4a) for the trivial class): this is part of the structure of the
datum. -/
theorem cocycle_locallyTrivial (D : S.Datum) (v : Place F) :
    Cohomologous (S.L.weilPullback (S.localization v).toMonoidHom) 1
      (D.cocycle ∘ S.localization v) :=
  D.locallyCohomologous v

/-- Equivalence of global data. -/
abbrev setoid : Setoid S.Datum :=
  GlobalEndoscopicDatum.equivalenceSetoid S.L.untwisted 1 S.localization

/-- A global datum is relevant if it is equivalent to a datum with a realization that is
relevant at every place (Arthur, *A stable trace formula I*, §4, p. 57). -/
def IsRelevant (D : S.Datum) : Prop :=
  ∃ E : S.Datum, D.Equivalent E ∧ ∃ R : Realization E, R.IsRelevant

/-- Transport of realizations along equivalences: a realization of `D` gives a realization of
any equivalent datum by the same group, relevant if the given one is. -/
def RealizationTransportStatement : Prop :=
  ∀ D E : S.Datum, D.Equivalent E → ∀ R : Realization D,
    ∃ R' : Realization E, R'.group = R.group ∧ (R.IsRelevant → R'.IsRelevant)

/-- Relevant global data that are elliptic. -/
def IsEllipticRelevant (D : S.Datum) : Prop :=
  S.IsRelevant D ∧ D.datum.IsElliptic

/-- Relevant global data that are unramified outside `V`. -/
def IsRelevantOutside (V : Finset (Place F)) (D : S.Datum) : Prop :=
  S.IsRelevant D ∧ S.IsUnramifiedOutside D V

/-- The defining condition of `E_ell(G,V)`: relevant, elliptic and unramified outside `V`. -/
def IsEllipticOutside (V : Finset (Place F)) (D : S.Datum) : Prop :=
  S.IsRelevant D ∧ D.datum.IsElliptic ∧ S.IsUnramifiedOutside D V

/-- Equivalence classes of global data satisfying `P`. -/
def ClassesWith (P : S.Datum → Prop) : Type :=
  Quotient (S.setoid.comap (Subtype.val : {D : S.Datum // P D} → S.Datum))

/-- `E(G)`: equivalence classes of relevant global data. -/
abbrev E : Type := S.ClassesWith S.IsRelevant

/-- `E_ell(G)`: equivalence classes of relevant elliptic global data. -/
abbrev Eell : Type := S.ClassesWith S.IsEllipticRelevant

/-- `E(G,V)`: equivalence classes of relevant global data unramified outside `V`. -/
abbrev EOutside (V : Finset (Place F)) : Type := S.ClassesWith (S.IsRelevantOutside V)

/-- `E_ell(G,V)`: equivalence classes of relevant elliptic global data unramified outside
`V`. -/
abbrev EellOutside (V : Finset (Place F)) : Type := S.ClassesWith (S.IsEllipticOutside V)

variable {S}

/-- The class of a datum. -/
def ClassesWith.mk {P : S.Datum → Prop} (D : S.Datum) (hD : P D) : S.ClassesWith P :=
  Quotient.mk _ ⟨D, hD⟩

/-- The map of classes induced by an implication of conditions. -/
def ClassesWith.map {P Q : S.Datum → Prop} (h : ∀ D, P D → Q D) :
    S.ClassesWith P → S.ClassesWith Q :=
  Quotient.map' (Subtype.map id h) (fun _ _ hab => hab)

theorem ClassesWith.map_mk {P Q : S.Datum → Prop} (h : ∀ D, P D → Q D) (D : S.Datum)
    (hD : P D) : ClassesWith.map h (ClassesWith.mk D hD) = ClassesWith.mk D (h D hD) :=
  rfl

theorem ClassesWith.map_injective {P Q : S.Datum → Prop} (h : ∀ D, P D → Q D) :
    Function.Injective (ClassesWith.map (S := S) h) := by
  intro a b hab
  induction a using Quotient.inductionOn with | h a => ?_
  induction b using Quotient.inductionOn with | h b => ?_
  have hab' : (Quotient.mk (S.setoid.comap (Subtype.val : {D : S.Datum // Q D} → S.Datum))
      (Subtype.map id h a)) = Quotient.mk _ (Subtype.map id h b) := hab
  have hr := Quotient.exact hab'
  exact Quotient.sound hr

theorem ClassesWith.map_map {P Q R : S.Datum → Prop} (h : ∀ D, P D → Q D)
    (k : ∀ D, Q D → R D) (a : S.ClassesWith P) :
    ClassesWith.map k (ClassesWith.map h a) = ClassesWith.map (fun D hD => k D (h D hD)) a := by
  induction a using Quotient.inductionOn with | h a => rfl

theorem ClassesWith.map_id {P : S.Datum → Prop} (a : S.ClassesWith P) :
    ClassesWith.map (fun _ hD => hD) a = a := by
  induction a using Quotient.inductionOn with | h a => rfl

/-- The inclusion `E_ell(G) ⊆ E(G)`. -/
def Eell.toE : S.Eell → S.E := ClassesWith.map fun _ hD => hD.1

/-- The inclusion `E_ell(G,V) ⊆ E_ell(G)`. -/
def EellOutside.toEell {V : Finset (Place F)} : S.EellOutside V → S.Eell :=
  ClassesWith.map fun _ hD => ⟨hD.1, hD.2.1⟩

/-- The inclusion `E_ell(G,V) ⊆ E(G,V)`. -/
def EellOutside.toEOutside {V : Finset (Place F)} : S.EellOutside V → S.EOutside V :=
  ClassesWith.map fun _ hD => ⟨hD.1, hD.2.2⟩

/-- The inclusion `E(G,V) ⊆ E(G)`. -/
def EOutside.toE {V : Finset (Place F)} : S.EOutside V → S.E :=
  ClassesWith.map fun _ hD => hD.1

/-- Enlarging the finite set: `E(G,V) ⊆ E(G,V')` for `V ⊆ V'`. -/
def EOutside.enlarge {V V' : Finset (Place F)} (hV : V ⊆ V') : S.EOutside V → S.EOutside V' :=
  ClassesWith.map fun _ hD => ⟨hD.1, hD.2.mono hV⟩

/-- Enlarging the finite set: `E_ell(G,V) ⊆ E_ell(G,V')` for `V ⊆ V'`. -/
def EellOutside.enlarge {V V' : Finset (Place F)} (hV : V ⊆ V') :
    S.EellOutside V → S.EellOutside V' :=
  ClassesWith.map fun _ hD => ⟨hD.1, hD.2.1, hD.2.2.mono hV⟩

theorem Eell.toE_injective : Function.Injective (Eell.toE (S := S)) :=
  ClassesWith.map_injective _

theorem EellOutside.toEell_injective {V : Finset (Place F)} :
    Function.Injective (EellOutside.toEell (S := S) (V := V)) :=
  ClassesWith.map_injective _

theorem EellOutside.enlarge_injective {V V' : Finset (Place F)} (hV : V ⊆ V') :
    Function.Injective (EellOutside.enlarge (S := S) hV) :=
  ClassesWith.map_injective _

theorem EellOutside.enlarge_refl {V : Finset (Place F)} (a : S.EellOutside V) :
    EellOutside.enlarge (subset_refl V) a = a :=
  ClassesWith.map_id a

theorem EellOutside.enlarge_trans {V V' V'' : Finset (Place F)} (hV : V ⊆ V')
    (hV' : V' ⊆ V'') (a : S.EellOutside V) :
    EellOutside.enlarge hV' (EellOutside.enlarge hV a) = EellOutside.enlarge (hV.trans hV') a :=
  ClassesWith.map_map _ _ a

theorem EellOutside.toEell_enlarge {V V' : Finset (Place F)} (hV : V ⊆ V')
    (a : S.EellOutside V) :
    EellOutside.toEell (EellOutside.enlarge hV a) = EellOutside.toEell a :=
  ClassesWith.map_map _ _ a

/-! ### Invariance of the defining conditions under equivalence -/

section Invariance

variable {D E : S.Datum} {x : ComplexGL S.L.untwisted.n}

theorem mem_group_of_isEquivalence (h : D.IsEquivalence E x) {y : ComplexGL S.L.untwisted.n × S.W}
    (hy : y ∈ D.datum.group) :
    MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W x * y * (MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W x)⁻¹ ∈
      E.datum.group := by
  have hm := Subgroup.smul_mem_pointwise_smul y
    (ConjAct.toConjAct (MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W x)) D.datum.group hy
  rw [h.2.1, ConjAct.toConjAct_smul] at hm
  exact hm

theorem conj_mem_dual_of_isEquivalence (h : D.IsEquivalence E x) {g : ComplexGL S.L.untwisted.n}
    (hg : g ∈ D.datum.dual) : x * g * x⁻¹ ∈ E.datum.dual := by
  change MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W (x * g * x⁻¹) ∈ E.datum.group
  rw [map_mul, map_mul, map_inv]
  exact mem_group_of_isEquivalence h hg

/-- Being unramified at a place is invariant under equivalence. -/
theorem IsUnramifiedAt.of_isEquivalence {v : FinitePlace F} (h : D.IsEquivalence E x)
    (hD : S.IsUnramifiedAt D v) : S.IsUnramifiedAt E v := by
  intro w hw
  obtain ⟨g, hg, hc⟩ := hD w hw
  refine ⟨x * g * x⁻¹, ?_, fun y hy => ?_⟩
  · have hm := mem_group_of_isEquivalence h hg
    convert hm using 1
    ext <;> simp
  · have hy' := conj_mem_dual_of_isEquivalence h.symm hy
    have hgy := hc _ hy'
    calc x * g * x⁻¹ * y * (x * g * x⁻¹)⁻¹ = x * (g * (x⁻¹ * y * x⁻¹⁻¹) * g⁻¹) * x⁻¹ := by
          group
      _ = y := by rw [hgy]; group

theorem IsUnramifiedOutside.of_isEquivalence {V : Finset (Place F)} (h : D.IsEquivalence E x)
    (hD : S.IsUnramifiedOutside D V) : S.IsUnramifiedOutside E V :=
  fun v hv => (hD v hv).of_isEquivalence h

/-- Ellipticity is invariant under equivalence. -/
theorem isElliptic_of_isEquivalence (h : D.IsEquivalence E x) (hD : D.datum.IsElliptic) :
    E.datum.IsElliptic := by
  intro k hk
  have hsub : (fun g => x⁻¹ * g * x) '' {g | g ∈ E.datum.dual ∧ ∀ y ∈ E.datum.group,
      MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W g * y = y * MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W g} ⊆
      {g | g ∈ D.datum.dual ∧ ∀ y ∈ D.datum.group,
        MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W g * y = y * MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W g} := by
    rintro _ ⟨g, ⟨hg, hgc⟩, rfl⟩
    have hg' := conj_mem_dual_of_isEquivalence h.symm hg
    rw [inv_inv] at hg'
    refine ⟨hg', fun y hy => ?_⟩
    have hgy := hgc _ (mem_group_of_isEquivalence h hy)
    rw [map_mul, map_mul, map_inv]
    set X := MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W x
    set G := MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W g
    calc X⁻¹ * G * X * y = X⁻¹ * (G * (X * y * X⁻¹)) * X := by group
      _ = X⁻¹ * ((X * y * X⁻¹) * G) * X := by rw [hgy]
      _ = y * (X⁻¹ * G * X) := by group
  have h1 : (1 : ComplexGL S.L.untwisted.n) ∈ {g | g ∈ E.datum.dual ∧ ∀ y ∈ E.datum.group,
      MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W g * y = y * MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W g} :=
    ⟨E.datum.dual.one_mem, fun y _ => by rw [map_one, one_mul, mul_one]⟩
  have hcont : Continuous (fun g : ComplexGL S.L.untwisted.n => x⁻¹ * g * x) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hk' := hcont.continuousOn.image_connectedComponentIn_subset h1 ⟨k, hk, rfl⟩
  have hone : x⁻¹ * (1 : ComplexGL S.L.untwisted.n) * x = 1 := by group
  simp only [hone] at hk'
  have hz := hD (connectedComponentIn_mono 1 hsub hk')
  have hcomm : x * (x⁻¹ * k * x) = (x⁻¹ * k * x) * x :=
    Subgroup.mem_centralizer_iff.mp hz.2 x h.1
  have hk_eq : k = x⁻¹ * k * x := by
    calc k = x * (x⁻¹ * k * x) * x⁻¹ := by group
      _ = x⁻¹ * k * x := by rw [hcomm]; group
  rw [hk_eq]
  exact hz

theorem IsEquivalence.isElliptic_iff (h : D.IsEquivalence E x) :
    D.datum.IsElliptic ↔ E.datum.IsElliptic :=
  ⟨isElliptic_of_isEquivalence h, isElliptic_of_isEquivalence h.symm⟩

theorem IsEquivalence.isUnramifiedAt_iff {v : FinitePlace F} (h : D.IsEquivalence E x) :
    S.IsUnramifiedAt D v ↔ S.IsUnramifiedAt E v :=
  ⟨fun hD => hD.of_isEquivalence h, fun hE => hE.of_isEquivalence h.symm⟩

/-- Relevance is invariant under equivalence. -/
theorem IsRelevant.of_equivalent (h : D.Equivalent E) (hD : S.IsRelevant D) :
    S.IsRelevant E := by
  obtain ⟨E', hE', R, hR⟩ := hD
  exact ⟨E', (S.setoid.iseqv.trans (S.setoid.iseqv.symm h) hE'), R, hR⟩

theorem IsEllipticOutside.of_equivalent {V : Finset (Place F)} (h : D.Equivalent E)
    (hD : S.IsEllipticOutside V D) : S.IsEllipticOutside V E := by
  obtain ⟨y, hy⟩ := h
  exact ⟨hD.1.of_equivalent ⟨y, hy⟩, isElliptic_of_isEquivalence hy hD.2.1,
    hD.2.2.of_isEquivalence hy⟩

/-- Under transport of realizations, relevance is the existence of a relevant realization of
the datum itself. -/
theorem isRelevant_iff (hT : S.RealizationTransportStatement) (D : S.Datum) :
    S.IsRelevant D ↔ ∃ R : Realization D, R.IsRelevant := by
  constructor
  · rintro ⟨E, hDE, R, hR⟩
    obtain ⟨R', -, hR'⟩ := hT E D (S.setoid.iseqv.symm hDE) R
    exact ⟨R', hR' hR⟩
  · rintro ⟨R, hR⟩
    exact ⟨D, S.setoid.iseqv.refl D, R, hR⟩

end Invariance

/-! ### Realizations and localization -/

/-- The localization of a realized datum at `v` has the dual group of the realizing group. -/
theorem Realization.localize_dual {D : S.Datum} (R : Realization D) (v : Place F) :
    (D.localize v).dual = R.galoisL.dual :=
  (D.localize_dual v).trans R.dual_eq.symm

/-! ### The ordinary group case -/

/-- In the ordinary group case every local K-group `G_v` has a single component: the
localization of the K-group is the localized group itself. -/
theorem IsOrdinary.subsingleton_localIndex (h : S.IsOrdinary) (v : Place F) :
    Subsingleton (S.G.localGroup v).Index := by
  classical
  refine ⟨fun a b => ?_⟩
  obtain ⟨i₀⟩ := S.G.nonempty
  let t : ∀ w, (S.G.localGroup w).Index := fun w => (S.G.localization w).index i₀
  obtain ⟨i, hi⟩ := S.G.components.2 (Function.update t v a)
  obtain ⟨k, hk⟩ := S.G.components.2 (Function.update t v b)
  have hik : i = k := @Subsingleton.elim _ h i k
  subst hik
  have hab := congrFun (hi.symm.trans hk) v
  simpa using hab

end Setting

end Langlands.Endoscopy.Global
