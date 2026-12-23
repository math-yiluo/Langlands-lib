import Langlands.Ngo.Nonstandard.MeetingSupports
import Langlands.Ngo.Support.SupportFiltration

/-! # The filtration test on a pointed chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U B Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {C : Db ℓ X} {j : U ⟶ X}
    {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B}
    {K : Type u} [Field K]

/-- The strict upper interval used for comparison contains every larger
occurring support, even when the family is cut down by the open. -/
theorem meetingSupports_above (i : meetingSupports h C j) {Z : Set X}
    (occ : (supportOccurrences ℓ h C Z).Nonempty) (hZ : i.val ⊂ Z) :
    ∃ t : {t : meetingSupports h C j // i < t}, t.val.val = Z := by
  obtain ⟨x, hx, hxj⟩ := i.property.2
  exact ⟨⟨⟨Z, occ, x, hZ.1 hx, hxj⟩, hZ⟩, rfl⟩

/-- Choice of points for the filtration. The defect takes its minimum there.
The points may lie in smaller strata of the same defect. -/
def SupportParameters (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (p : B ⟶ Y)
    (Δ : GeometricDeltaFunction Y) (r : X ⟶ B) (j : U ⟶ X)
    (x : meetingSupports h C j → X) (z δ : meetingSupports h C j → ℕ) : Prop :=
  ∀ i, x i ∈ i.val ∩ Set.range j.base ∧ topologicalKrullDim i.val = (z i : ℕ∞) ∧
    pointedDefect p Δ r (x i) (δ i) ∧ MinimumDefect (pointedDefect p Δ r) i.val (δ i)

variable {x : meetingSupports h C j → X} {z δ : meetingSupports h C j → ℕ}

/-- Inclusion of supports reverses their minimum defects. -/
theorem SupportParameters.antitone (P : SupportParameters h C p Δ r j x z δ) : Antitone δ :=
  fun i t hit => (P t).2.2.2.2 _ (hit (P i).1.1) _ (P i).2.2.1

/-- Generic points give simultaneous choices, using the dimension part
of support geometry for a simple constituent on each support. -/
theorem exists_supportParameters [IsOpenImmersion j] [IrreducibleSpace X]
    (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (r : X ⟶ B)
    (loci : HasDeltaLoci B (fun b => deltaAtPoint Y Δ (p b)))
    (geom : SupportGeometryStatement.{u}) (hK : IsFiniteOrGeometric K)
    (hne : ringChar K ≠ ℓ) (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a]
    {s : ℕ} (hdim : topologicalKrullDim X = (s : ℕ∞)) :
    ∃ x z δ, SupportParameters h C p Δ r j x z δ ∧ ∀ i, IsGenericPoint (x i) i.val := by
  have dim (i : meetingSupports h C j) : ∃ n : ℕ, topologicalKrullDim i.val = (n : ℕ∞) := by
    obtain ⟨_, T, ht, he⟩ := i.property.1
    let := ht.1
    obtain ⟨n, hn, _⟩ := geom K hK ℓ hne X a s hdim T
    exact ⟨n, he ▸ hn⟩
  choose z hz using dim
  choose x hxj hx using fun i : meetingSupports h C j => (meetingSupports_generic hK hne a i).2.2
  exact ⟨x, z, fun i => deltaAtPoint Y Δ (p (r (x i))), fun i =>
    ⟨⟨(hx i).mem, hxj i⟩, hz i, rfl, (minimum_pointedDefect_iff loci (hx i)).mpr rfl⟩, hx⟩

/-- Apply the support induction on the open. Only the total fibres are
assumed free. Comparison of rows for a larger support may use the result
of the induction at that support. -/
theorem SupportParameters.pointedFreeAction (P : SupportParameters h C p Δ r j x z δ)
    (loci : HasDeltaLoci B (fun b => deltaAtPoint Y Δ (p b)))
    (filtration : SupportFiltrationStatement.{u}) (hK : IsFiniteOrGeometric K)
    (hne : ringChar K ≠ ℓ) (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ) (S : meetingSupports h C j → ℤ → Heart ℓ X) (V : meetingSupports h C j → Type (u+1))
    [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl ℓ) (V i)]
    [∀ i, Module.Finite (PadicAlgCl ℓ) (V i)] :
    let A := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
    let H := fun i => stalkTotal ℓ C (x i)
    let M := fun i => supportRow ℓ (S i) (x i) (-(z i : ℤ))
    let J := fun i : meetingSupports h C j => {t : meetingSupports h C j // i < t}
    let R := fun i (t : J i) => supportRow ℓ (S t.val) (x i)
    ∀ [∀ i, Module (A i) (H i)] [∀ i, IsScalarTower (PadicAlgCl ℓ) (A i) (H i)]
      [∀ i, Module.Finite (PadicAlgCl ℓ) (H i)] [∀ i, Module.Free (A i) (H i)]
      [∀ i, Module (A i) (M i)] [∀ i, IsScalarTower (PadicAlgCl ℓ) (A i) (M i)]
      [∀ i, Nontrivial (M i)] [∀ i (t : J i) m, Module (A i) (R i t m)],
      (∀ i, SupportPieces ℓ h C i.val (S i)) →
      (∀ i, Module.finrank (PadicAlgCl ℓ) (V i) = 2 * (d - δ i)) →
      (∀ i, RowLowering ℓ (S i) (x i) (-(z i : ℤ)) (V i)) →
      (∀ i, SupportLayers (A i) (H i) (M i) (z i) (J i) (R i)) →
      (∀ i (t : J i), Module.Free (A t.val) (M t.val) → ∀ m, Module.Free (A i) (R i t m)) →
      PointedFreeAction h C d p Δ r j := by
  intro A H M J R _ _ _ _ _ _ _ _ pieces rank lower layers compare
  let : Finite (meetingSupports h C j) := (finite_meetingSupports hK hne a h C j).to_subtype
  have free := filtration ℓ X h C d (meetingSupports h C j) x z δ S V
    (fun i => (P i).1.1) pieces rank lower layers compare
  intro Z y hy hyj occ n hn
  let i : meetingSupports h C j := ⟨Z, occ, y, hy.mem, hyj⟩
  have hd : deltaAtPoint Y Δ (p (r y)) = δ i :=
    (minimum_pointedDefect_iff loci hy).mp (P i).2.2.2
  have hz : n = z i := by
    have he := hn.symm.trans (P i).2.1
    exact_mod_cast (WithBot.coe_injective he)
  rw [hd, hz]
  exact (free i).2

end Langlands.Ngo.Nonstandard
