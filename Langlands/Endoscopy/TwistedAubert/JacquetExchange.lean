import Langlands.Endoscopy.TwistedAubert.SupportExchange
import Langlands.Endoscopy.TwistedAubert.ColumnGeometry
import Langlands.Representation.CompactCoefficient.SemisimplicityProof
import Langlands.Representation.Jacquet.BlockCompressionProof
import Langlands.Representation.Jacquet.ExactProof

/-! # Descent of support exchange to Jacquet images -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.SupportExchange
open Representation

universe u v w z
variable {N : Type u} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ N V}
    {G : Type w} [Group G] {R : Rep.{z} ℂ G} {k : ℕ}
    {F : ObjectRepFiltration R k} {T : Module.End ℂ R} {τ : Equiv.Perm (Fin k)}

/-- Images of two subrepresentations in the coinvariants intersect in the
image of their intersection. The representative is a common compact average. -/
theorem common_average
    (hN : ∀ s : Finset N, ∃ K : OpenSubgroup N,
      IsCompact (K : Set N) ∧ ∀ g ∈ s, g ∈ K)
    (hρ : IsSmooth ρ) (A B : Subrepresentation ρ)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (h : Coinvariants.mk ρ x = Coinvariants.mk ρ y) :
    ∃ z ∈ A, z ∈ B ∧ Coinvariants.mk ρ z = Coinvariants.mk ρ x := by
  have hd : x - y ∈ Coinvariants.ker ρ := by
    apply (Coinvariants.mk_eq_zero ρ).mp
    rw [map_sub,h,sub_self]
  obtain ⟨K,hK,hxy⟩ := (coinvariants_mem_ker_iff_compact hN ρ _).mp hd
  have he := (Compact.averageMap_eq_zero_iff ρ hρ K hK _).mpr hxy
  rw [map_sub,sub_eq_zero] at he
  refine ⟨_, CompactCoefficientSemisimplicity.averageMap_mem ρ hρ K hK A hx, ?_, ?_⟩
  · rw [he]
    exact CompactCoefficientSemisimplicity.averageMap_mem ρ hρ K hK B hy
  · exact Jacquet.map_averageMap_of_forall_eq ρ hρ K hK (Coinvariants.mk ρ) x _
      (fun g => Coinvariants.mk_self_apply ρ g.val x)

/-- Conditions on sections before taking coinvariants. The steps may come
from restriction of an induced representation to a unipotent radical. -/
structure Sections (S : Fin (k+1) → Subrepresentation ρ)
    (U : Module.End ℂ V) (τ : Equiv.Perm (Fin k)) : Prop where
  square : Function.Involutive U
  stable : ∀ i g x, U x ∈ S i → U (ρ g x) ∈ S i
  lower : ∀ i x, x ∈ S i.succ → U x ∈ S (τ i).castSucc → x ∈ S i.castSucc
  lift : ∀ i x, x ∈ S i.succ →
    ∃ y ∈ S i.castSucc, U (x - y) ∈ S (τ i).succ

variable {S : Fin (k+1) → Subrepresentation ρ} {U : Module.End ℂ V}

/-- Pass the two support conditions through a quotient whose fibers are
exactly the fibers of the coinvariant projection. -/
theorem Sections.descend (h : Sections S U τ) (ht : Function.Involutive τ)
    (hN : ∀ s : Finset N, ∃ K : OpenSubgroup N,
      IsCompact (K : Set N) ∧ ∀ g ∈ s, g ∈ K)
    (hρ : IsSmooth ρ) (q : V →ₗ[ℂ] R) (hq : Function.Surjective q)
    (he : ∀ x y, q x = q y ↔ Coinvariants.mk ρ x = Coinvariants.mk ρ y)
    (hU : ∀ x, T (q x) = q (U x))
    (hs : ∀ i x, x ∈ F.subrepresentation i ↔ ∃ y ∈ S i, q y = x) :
    SupportExchange F T τ where
  twice := ht
  square x := by
    obtain ⟨v,rfl⟩ := hq x
    rw [hU,hU,h.square]
  lower i x hx hy := by
    obtain ⟨v,hv,rfl⟩ := (hs _ _).mp hx
    obtain ⟨w,hw,hwv⟩ := (hs _ _).mp hy
    let B : Subrepresentation ρ :=
      ⟨(S (τ i).castSucc).toSubmodule.comap U,fun g x hx => h.stable _ g x hx⟩
    have hb : U w ∈ B := by
      change U (U w) ∈ S (τ i).castSucc
      rw [h.square]
      exact hw
    have eq : q v = q (U w) := by
      rw [← hU, hwv, hU, hU, h.square]
    obtain ⟨z,hz,hb',heq⟩ := common_average hN hρ (S i.succ) B hv hb ((he _ _).mp eq)
    exact (hs _ _).mpr ⟨z,h.lower i z hz hb',(he _ _).mpr heq⟩
  lift i x hx := by
    obtain ⟨v,hv,rfl⟩ := (hs _ _).mp hx
    obtain ⟨w,hw,htw⟩ := h.lift i v hv
    refine ⟨q w,(hs _ _).mpr ⟨w,hw,rfl⟩,?_⟩
    rw [← map_sub,hU]
    exact (hs _ _).mpr ⟨_,htw,rfl⟩

end Langlands.Endoscopy.TwistedAubert.SupportExchange

namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear Geometric Aubert.ActualCutComplex InductionTransport

universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n : ℕ} (Y : GLComplex.{u,v} D n) {s : Cuts n}

private def identifyChange (a b : Cuts n) (h : a = b) : letI := D.topology
    Change Y.θ (half D a) (half D b) (inflated D Y.A a) (inflated D Y.A b) →
    Change Y.θ (half D b) (half D b) (inflated D Y.A b) (inflated D Y.A b) := by
  subst a
  exact id

private theorem identify_mk (a b : Cuts n) (h : a = b) : letI := D.topology
    ∀ (c : Change Y.θ (half D a) (half D b) (inflated D Y.A a) (inflated D Y.A b))
      (v : Y.A), (Y.identifyChange a b h c).value ((shape b).jacquetMk (action D Y.A) v) =
      c.value ((shape a).jacquetMk (action D Y.A) v) := by
  subst a
  intro c v
  rfl

theorem stableValue_mk (hs : reflect s = s) (v : Y.A) :
    Y.stableValue hs ((shape s).jacquetMk (action D Y.A) v) =
      (shape s).jacquetMk (action D Y.A) (Y.T v) :=
  Y.identify_mk _ _ hs (change D Y.θ Y.A Y.T Y.ht Y.m Y.c s) v

abbrev radicalAction (s : Cuts n) :=
  ((action D Y.A).comp ((shape s).parabolic E.Carrier).subtype).comp
    ((shape s).unipotentRadical E.Carrier).subtype

namespace Columns
variable {Y} (L : Y.Columns) (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s))

set_option maxHeartbeats 1000000 in
/-- Original sections supported on an initial union of cells in the column chart. -/
def sections (i : Fin (O.length+1)) : Subrepresentation (Y.radicalAction s) := by
  let := D.topology
  let A := ((parabolicInductionSupportFiltration D L.shape (Aubert.ActualCutComplex.shape s)
    O.cells).step i).obj L.source
  refine ⟨A.toSubmodule.comap L.equiv.toLinearEquiv.toLinearMap,?_⟩
  intro g x hx
  exact Eq.mpr (congrArg (fun z => z ∈ A)
    (L.equiv.toIntertwiningMap.isIntertwining _ _ g.val.val x))
    (A.apply_mem_toSubmodule g.val hx)

set_option maxHeartbeats 1000000 in
theorem mem_support (i : Fin (O.length+1)) (x : Y.leviRep s) :
    x ∈ (L.support O).subrepresentation i ↔
      ∃ y ∈ L.sections O i, (Aubert.ActualCutComplex.shape s).jacquetMk (action D Y.A) y = x := by
  let := D.topology
  obtain ⟨v,rfl⟩ := (Aubert.ActualCutComplex.shape s).jacquetMk_surjective (action D Y.A) x
  let C := Aubert.ActualCutComplex.shape s
  let A := ((parabolicInductionSupportFiltration D L.shape C O.cells).step i).obj L.source
  change (∃ y ∈ A, C.jacquetMk
    ((D.normalizedParabolicInductionFunctor L.shape).obj L.source).representation y =
      (L.jacquetIso s).inv.hom (C.jacquetMk (action D Y.A) v)) ↔ _
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨w,rfl⟩ := L.equiv.surjective y
    refine ⟨w,hy,?_⟩
    apply (Representation.equivOfIso (L.jacquetIso s).symm).injective
    exact e
  · rintro ⟨w,hw,e⟩
    refine ⟨L.equiv w,hw,?_⟩
    rw [← e]
    rfl

theorem sections_stable (hs : reflect s = s) (i : Fin (O.length+1))
    (g : (Aubert.ActualCutComplex.shape s).unipotentRadical E.Carrier)
    (x : Y.A) (hx : Y.T x ∈ L.sections O i) :
    Y.T (Y.radicalAction s g x) ∈ L.sections O i := by
  have hg := (Y.m.radical s g.val.val).mp (by rw [hs]; exact ⟨g.val,g.property,rfl⟩)
  obtain ⟨b,hb,he⟩ := hg
  change b.val = Y.θ g.val.val at he
  change Y.T (action D Y.A g.val.val x) ∈ _
  rw [Y.ht,← he]
  exact (L.sections O i).apply_mem_toSubmodule ⟨b,hb⟩ hx

set_option maxHeartbeats 1250000 in
/-- The support conditions on sections give actual evaluation domains at a
stable cut, using the action on its normalized Jacquet module. -/
theorem exchange (hs : reflect s = s) {τ : Equiv.Perm (Fin O.length)}
    (ht : Function.Involutive τ) (hsq : Function.Involutive Y.T)
    (hl : ∀ i x, x ∈ L.sections O i.succ →
      Y.T x ∈ L.sections O (τ i).castSucc → x ∈ L.sections O i.castSucc)
    (hp : ∀ i x, x ∈ L.sections O i.succ →
      ∃ y ∈ L.sections O i.castSucc, Y.T (x - y) ∈ L.sections O (τ i).succ) :
    SupportExchange (L.support O) (Y.stableValue hs) τ := by
  let := D.topology
  let C := Aubert.ActualCutComplex.shape s
  let := D.unipotentRadicalTopologicalGroup C
  have H : SupportExchange.Sections (L.sections O) Y.T.toLinearMap τ :=
    ⟨hsq,L.sections_stable O hs,hl,hp⟩
  exact H.descend ht (Parabolic.unipotentFiniteContainment E D C)
    (Parabolic.isSmooth_radical E D C (action D Y.A) Y.A.property)
    (C.jacquetMk (action D Y.A)) (C.jacquetMk_surjective (action D Y.A))
    (fun _ _ => Iff.rfl) (Y.stableValue_mk hs) (L.mem_support O)

end Columns
end Langlands.Endoscopy.TwistedAubert.GLComplex
