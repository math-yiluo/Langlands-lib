import Langlands.Endoscopy.Tempered.MatrixGeneratorStatement
import Langlands.Endoscopy.Tempered.ReflectionLift
import Langlands.Endoscopy.Tempered.EvenParabolicSign
import Langlands.Endoscopy.Tempered.EvenLeviTopologyProof

/-! # Ordered generator data for the full even orthogonal parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet ClassicalTits InducedLabels
open EvenOrthogonal.MatrixModel
open scoped Classical Langlands.PadicField.CanonicalLocalField ClassicalTits.Even.PadicFull
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
set_option autoImplicit false
universe u t v k i g r o a l f b d m n

namespace MatrixGenerator

/-- Every tuple of GL coordinates comes from a single matrix block tuple. -/
private theorem blocks_surjective {N : ℕ} {F : Type m} [Field F] {c : EvenOrthogonal.Cuts N}
    {J : Type i} {X : J → Type g} [∀ j, Group (X j)] (β : J ≃ ↥c.ends)
    (φ : ∀ j, GeneralLinear (c.width (β j)) F ≃* X j) :
    Function.Surjective (fun a : c.Blocks F => fun j => φ j (a (β j))) := by
  intro z
  let h := fun j => (φ j).symm (z j)
  obtain ⟨a, ha⟩ := (Equiv.piCongrLeft' (fun b => GeneralLinear (c.width b) F) β.symm).surjective h
  refine ⟨a, ?_⟩
  funext j
  exact (φ j).toEquiv.eq_symm_apply.mp (congrFun ha j)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{m} p) {M : ℕ} {δ : F.Carrierˣ}

private theorem block_read (s : EvenOrthogonal.StandardFlag M δ)
    {α : (s.cuts.Blocks F.Carrier × Even.fullPoints (M - s.cuts.last) δ) →* Even.fullM s}
    (hα : IsFullBlockLeviProduct F s α) {es} (hes : IsEvenBlockChart F s es)
    (a : s.cuts.Blocks F.Carrier) (z : EvenOrthogonal.special (M - s.cuts.last) δ) :
    (α (a, Even.FullLevi.chart F _ δ z.val)).val.val =
      (es (a, Comparison.specialEquiv _ δ z)).val.val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := (Comparison.coordEquiv M).surjective i
  obtain ⟨j, rfl⟩ := (Comparison.coordEquiv M).surjective j
  exact (hα a z.val i j).trans (hes a z i j).symm

private theorem wing_read (c : EvenOrthogonal.Cuts M) (w : {w : F.Carrier // w ^ 2 = δ.val})
    {α : c.finish.Blocks F.Carrier →* Even.fullM (⟨c, some w⟩ : EvenOrthogonal.StandardFlag M δ)}
    (hα : IsFullWingLeviProduct F c w α) {es} (hes : IsEvenWingChart F (d := δ) c w es)
    (a : c.finish.Blocks F.Carrier) : (α a).val.val = (es a).val.val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := (Comparison.coordEquiv M).surjective i
  obtain ⟨j, rfl⟩ := (Comparison.coordEquiv M).surjective j
  exact (hα a i j).trans (hes a i j).symm

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t, v, k, i, g, r, o} K} {D : B.Transfers.{t, v, k, i, g, r, o, a}}
    {R : D.Operators} {x : Key K} {q : B.Presentation x} {Y : R.linear.Twists q}
    {e : (B.group x).X ≃* Even.fullPoints M δ} {s : EvenOrthogonal.StandardFlag M δ}

/-- Restrict the full section to the connected residual group to read the reflections. -/
private theorem chart (L : Type n) [Field L] [CharZero L] [Algebra F.Carrier L]
    (root : ∃ z : L, z ^ 2 = algebraMap F.Carrier L δ)
    (hs : R.SignedLifts q Y) (he : ∀ z, z ∈ (B.group x).identity ↔ e z ∈ Even.special M δ)
    (h : MatrixParabolic R q F Y e s) : ReflectionChart.{t, v, k, i, g, r, o, a, m, n} R q := by
  apply reflectionLift R q Y hs F L e he
  rcases h.2 with ⟨hflag, ι, α, -, hα, β, φ, hwidth, ht, hcoord⟩ |
    ⟨-, -, w, α, -, hα, β, φ, hwidth, ht, hcoord⟩
  · obtain ⟨b, hb⟩ := root
    obtain ⟨es, hes⟩ := (evenLeviTopologyStatement F M δ).1 s hflag
    let N := M - s.cuts.last
    let j : points N δ →* (B.group q.residual).X :=
      ι.symm.toMonoidHom.comp ((Even.FullLevi.chart F N δ).toMonoidHom.comp
        ((EvenOrthogonal.special N δ).subtype.comp (Comparison.specialEquiv N δ).symm.toMonoidHom))
    refine Or.inl ⟨b, hb, s, hflag, es, hes, j, β, φ, hwidth, ht, ?_⟩
    intro a z
    obtain ⟨z, rfl⟩ := (Comparison.specialEquiv N δ).surjective z
    have hj : ι (j (Comparison.specialEquiv N δ z)) = Even.FullLevi.chart F N δ z.val := by
      change ι (ι.symm (Even.FullLevi.chart F N δ
        ((Comparison.specialEquiv N δ).symm (Comparison.specialEquiv N δ z)).val)) = _
      rw [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
    rw [hcoord, hj]
    exact block_read F s hα hes a z
  · obtain ⟨es, hes⟩ := (evenLeviTopologyStatement F M δ).2 s.cuts w
    refine Or.inr ⟨s.cuts, w, es, hes, β, φ, hwidth, ht, ?_⟩
    intro a
    rw [hcoord]
    exact wing_read F s.cuts w hα hes a

private theorem section_mem (h : MatrixParabolic R q F Y e s) (u : R.linear.Levi q) :
    e ((R.model q).lift u).val ∈ Even.fullM s := by
  obtain ⟨z, t⟩ := u
  rcases h.2 with ⟨-, ι, α, -, -, β, φ, -, -, hcoord⟩ |
    ⟨-, ht, w, α, hw, -, β, φ, -, -, hcoord⟩
  · obtain ⟨a, rfl⟩ := blocks_surjective (c := s.cuts) β φ z
    rw [hcoord]
    exact (α (a, ι t)).property
  · obtain ⟨a, rfl⟩ := blocks_surjective (c := s.cuts.finish) β φ z
    rw [ht.elim t 1, hcoord]
    have hflag : s = ⟨s.cuts, some w⟩ := by rw [← hw]
    exact (congrArg Even.fullM hflag).symm ▸ (α a).property

/-- Recover the residual component from the section and the unipotent kernel. -/
private theorem sign (he : ∀ z, z ∈ (B.group x).identity ↔ e z ∈ Even.special M δ)
    (h : MatrixParabolic R q F Y e s) :
    ∃ χ : (B.group x).X →* ℂˣ,
      (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) ∧
      ∀ z : (R.model q).P, (χ z.val : ℂ) =
        if ((R.model q).project z).2 ∈ (B.group q.residual).identity then 1 else -1 := by
  let P := R.model q
  let L := fun z : P.P => P.lift (P.project z)
  let split := (Even.fullParabolicStatement F M δ s).1
  have hu (z : P.P) : (e (L z).val)⁻¹ * e z.val ∈ Even.fullN s := by
    rw [← map_inv, ← map_mul]
    apply h.1 ((L z)⁻¹ * z)
    rw [map_mul, map_inv, show P.project (L z) = P.project z from P.section_eq _, inv_mul_cancel]
  have hp (z : P.P) : e z.val ∈ Even.fullP s := by
    have hm : e (L z).val ∈ Even.fullP s := split.levi_le (section_mem F h _)
    exact ((Even.fullP s).mul_mem_cancel_left ((Even.fullP s).inv_mem hm)).mp
      (split.unipotent_le (hu z))
  obtain ⟨⟨χ, hχ⟩, restrict⟩ := evenParabolicSign F (B.group x) (B.group q.residual)
    (M := ∀ j, R.linear.points (q.gl j)) P e he s hp (by
      rcases h.2 with ⟨hs, ι, α, hi, hα, β, φ, -, -, hcoord⟩ | ⟨hl, ht, w, α, hw, -⟩
      · refine Or.inr ⟨hs, ι, α, hi, hα, ?_⟩
        intro z
        obtain ⟨a, ha⟩ := blocks_surjective (c := s.cuts) β φ (P.project z).1
        refine ⟨a, (split.projection_eq_iff _ _).mpr ?_⟩
        have hL : e (L z).val = (α (a, ι (P.project z).2)).val := by
          simpa only [ha, Prod.mk.eta] using hcoord a (P.project z).2
        rw [← hL]
        exact hu z
      · exact Or.inl ⟨by simp [hw], hl, ht⟩)
  exact ⟨χ, hχ, (restrict χ hχ).2⟩

end MatrixGenerator

set_option maxHeartbeats 2000000 in
/-- The same component character reads the residual sign on the parabolic and is
trivial on every integration subgroup supplied by `MatrixIntegrals`. Together with
the reflection chart this gives the data for `OrderedGeneratorData.tests`. -/
theorem matrixGenerator :
    MatrixGeneratorStatement.{u, t, v, k, i, g, r, o, a, l, f, b, d, m, n} := by
  intro V _ _ K B D Λ S A I R x q C Y hY p _ F M δ L _ _ _ root e he s h hA
  have hs : R.SignedLifts q Y := by
    intro w z
    unfold PacketTable.GeneralLinear.Twists.conjugate
    rw [hY]
    exact C.lift w z
  obtain ⟨χ, hχ, hP⟩ := MatrixGenerator.sign F he h
  refine ⟨⟨Λ, S, A, I, ⟨C⟩⟩, MatrixGenerator.chart F L root hs he h, χ, hχ, hP, ?_⟩
  intro j hj
  obtain ⟨T, ⟨s', hN⟩, hT⟩ := hA j hj
  refine ⟨T, ?_, hT⟩
  intro z hz
  have hz' := (he z).mpr (Even.fullN_le_special s' (hN z hz))
  exact Units.ext ((hχ z).trans (ite_eq_left hz'))

end Langlands.Endoscopy.Tempered
