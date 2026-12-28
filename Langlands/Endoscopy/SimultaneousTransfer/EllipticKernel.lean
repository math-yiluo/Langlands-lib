import Langlands.Endoscopy.SimultaneousTransfer.LeviCuspidal

/-! # The regular elliptic support criterion for complete Levi lists -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace LeviCoordinates
variable {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] {α : G ≅ G} {β : M ≅ M}
  (L : LeviCoordinates α β)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- A defining cocharacter of a proper twisted Levi is a witness to
nonellipticity at every point in its image. -/
theorem not_elliptic (hp : L.IsProper) (y : rationalPoints M) :
    ¬ EllipticAt α (L.chart.j y) := by
  intro h
  obtain ⟨χ, hχ⟩ := L.exists_defining
  have hz := h χ ((L.mem_chart_iff hχ _).mp ⟨y, rfl⟩)
  exact hp (hχ.1.2.trans (Dynamic.centralizer_eq_top_of_isCentral χ hz))

/-- A fixed cocharacter puts the given regular point on a common regular
row of the chart for a conjugate cocharacter. -/
theorem meets_of_fixed [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    (ss : LeviSemisimpleDescentStatement.{u}) (q : Regular α)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hχ : χ ≫ (adjointAt α q.val).hom = χ)
    (m : rationalPoints G) (hm : L.Defines (χ ≫ (G.innerIso m).inv)) :
    ∃ r : L.regular, (rationalTwist α).conj m q.val = (L.ambient r).val := by
  let e := G.innerIso m
  let y := (rationalTwist α).conj m q.val
  have hs : (χ ≫ e.inv) ≫ (adjointAt α y).hom = χ ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, adjointAt_conj]
    simp only [e, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, hχ]
  obtain ⟨x, hx⟩ := (L.mem_chart_iff hm y).mpr hs
  have hr : Nonempty (RegularModel α (L.chart.j x)) := by
    rw [hx]
    obtain ⟨R⟩ := q.property
    exact ⟨R.transport e (adjointAt_conj _ _ _)⟩
  exact ⟨⟨⟨x, L.regular_of_ambient x (ss _ _ _ _ L x hr) hr⟩, hr⟩, hx.symm⟩

end LeviCoordinates

namespace SourceSpace
variable (X : SourceSpace F)

/-- Classes supported on elliptic points among the regular evaluations. -/
def elliptic : Submodule ℂ X.tests.Q :=
  ⨅ q : {q : Regular X.α // ¬ EllipticAt X.α q.val}, LinearMap.ker (X.tests.eval q.val)

omit [CharZero F] in
theorem mem_elliptic (x : X.tests.Q) :
    x ∈ X.elliptic ↔ ∀ q : Regular X.α, X.tests.eval q x ≠ 0 → EllipticAt X.α q.val := by
  simp only [elliptic, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h q hn => Classical.byContradiction fun he => hn (h ⟨q, he⟩),
    fun h q => Classical.byContradiction fun hn => q.property (h q.val hn)⟩

/-- The list consists of proper charts and represents the twisted
centralizers of all noncentral cocharacters with a twisted fixed point. -/
structure LeviCover {I : Type w} (N : I → SourceSpace F) (L : ∀ i, SourceLevi X (N i)) :
    Prop where
  proper : ∀ i, (L i).L.IsProper
  complete : ∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G, ¬ IsCentral χ →
    (∃ y, χ ≫ (adjointAt X.α y).hom = χ) →
    ∃ i, ∃ m : rationalPoints X.G, (L i).L.Defines (χ ≫ (X.G.innerIso m).inv)

variable {X} {I : Type w} {N : I → SourceSpace F} {L : ∀ i, SourceLevi X (N i)}
  (C : X.LeviCover N L) (ss : LeviSemisimpleDescentStatement.{u}) (laws : RowLaws.{u})

include C ss in
theorem LeviCover.meets (q : Regular X.α) (hq : ¬ EllipticAt X.α q.val) :
    ∃ i, ∃ (r : (L i).L.regular) (m : rationalPoints X.G),
      (rationalTwist X.α).conj m q.val = ((L i).L.ambient r).val := by
  unfold EllipticAt at hq
  push Not at hq
  obtain ⟨χ, he, hn⟩ := hq
  obtain ⟨i, m, hm⟩ := C.complete χ hn ⟨q.val, he⟩
  obtain ⟨r, hr⟩ := (L i).L.meets_of_fixed ss q χ he m hm
  exact ⟨i, r, m, hr⟩

include C ss in
theorem LeviCover.kernel_eq (coh : X.D.Coherent) :
    (⨅ i, LinearMap.ker ((L i).constant laws.toDescentLaws)) = X.elliptic := by
  apply le_antisymm
  · intro x hx
    apply (X.mem_elliptic x).mpr
    intro q hn
    by_contra hq
    obtain ⟨i, r, m, hm⟩ := C.meets ss q hq
    have hz : (L i).constant laws.toDescentLaws x = 0 := (Submodule.mem_iInf _).mp hx i
    have he := Source.eval_conj coh X.d laws.conjugacy orbitalCharacter q _ m hm x
    rw [← (L i).eval laws.toDescentLaws, hz, map_zero] at he
    exact mul_ne_zero (Units.ne_zero _) hn he.symm
  · intro x hx
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    change (L i).constant laws.toDescentLaws x = 0
    apply SourceRestriction.eq_of_eval (L := (L i).L) (N i).d laws.separation
    intro q
    rw [(L i).eval, map_zero]
    by_contra hn
    have he := (X.mem_elliptic x).mp hx ((L i).L.ambient q) hn
    exact (L i).L.not_elliptic (C.proper i) q.val.val he

end SourceSpace

namespace LocalFamily
variable {Z : LocalFamily.{u,w} F} (ss : LeviSemisimpleDescentStatement.{u}) (laws : RowLaws.{u})

include ss in
theorem cuspidal_eq_elliptic (cover : Z.X.LeviCover Z.M Z.sourceLevi) (coh : Z.X.D.Coherent) :
    (Z.diagram laws.toDescentLaws).cuspidal = Z.X.elliptic :=
  cover.kernel_eq ss laws coh

namespace LeviTowers
variable {A : Z.LeviTowers} {p : Z.Proper} (C : A.SourceCharts) (hp : p ∈ A.reps)

include C hp in
omit [CharZero F] in
theorem SourceCharts.leviCover :
    (Z.M p).LeviCover (A.source p) (A.embedding p) :=
  ⟨C.proper p hp, C.complete p hp⟩

include C hp ss in
theorem SourceCharts.jointKernel_eq (coh : (Z.M p).D.Coherent) :
    A.jointKernel p laws.toDescentLaws = (Z.M p).elliptic :=
  (C.leviCover hp).kernel_eq ss laws coh

end LeviTowers
end LocalFamily

end Langlands.Endoscopy.SimultaneousTransfer
