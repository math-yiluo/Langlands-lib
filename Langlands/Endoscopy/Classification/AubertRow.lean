import Langlands.Endoscopy.Classification.AubertOrbit

/-! # Principal matching rows in two packet charts -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis
universe u v w i g r o a b d m n m' n' m'' n''

namespace PrincipalCuts
variable {A : LocalGroup.{m}} {B : LocalGroup.{n}} {θ : MulAut A.X}
    {A' : LocalGroup.{m'}} {B' : LocalGroup.{n'}} {θ' : MulAut A'.X}
    {A'' : LocalGroup.{m''}} {B'' : LocalGroup.{n''}} {θ'' : MulAut A''.X}
    (C : OrbitChart A A' θ θ') (J : OrbitChart B B' 1 1)
    [SecondCountableTopology A'.X] [SecondCountableTopology B'.X]

namespace Row

/-- Carry the factor on each source orbit along its embedding into the new chart. -/
def push (R : Row A B θ) : Row A' B' θ' where
  source := R.source.map C.embed
  target := R.target.map J.embed
  nonempty := R.nonempty.map
  factor := Function.extend C.push R.factor (fun _ => 1)

theorem factor_push (R : Row A B θ) (p : Orbit A θ) :
    (R.push C J).factor (C.push p) = R.factor p :=
  C.push_injective.extend_apply R.factor (fun _ => 1) p

theorem matches_push (R : Row A B θ) (f : SchwartzBruhat A'.X) (t : SchwartzBruhat B'.X) :
    (R.push C J).Matches f t ↔ R.Matches (Hecke.TestFunction.pullback C.e.toHomeomorph f)
      (Hecke.TestFunction.pullback J.e.toHomeomorph t) := by
  unfold Matches push
  dsimp only
  rw [Finset.sum_map, Finset.sum_map]
  refine iff_of_eq (congrArg₂ Eq (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_))
  · intro z _
    exact ((J.corresponds z).value_eq J.haar (fun _ => rfl)).symm
  · intro z _
    change ((R.push C J).factor (C.push z) : ℂ) * (C.push z).value f = _
    rw [factor_push]
    exact congrArg _ ((C.corresponds z).value_eq C.haar (fun _ => rfl)).symm

/-- A row pushed into two charts has the same rational indices and factors. -/
def change [SecondCountableTopology A''.X] [SecondCountableTopology B''.X]
    (D : OrbitChart A A'' θ θ'') (K : OrbitChart B B'' 1 1)
    (e : A'.X ≃ₜ* A''.X) (he : ∀ z, e (θ' z) = θ'' (e z)) (j : B'.X ≃ₜ* B''.X)
    (ha : ∀ z, e (C.e z) = D.e z) (hb : ∀ z, j (J.e z) = K.e z) (R : Row A B θ) :
    (R.push C J).Change e he j (R.push D K) := by
  let s := R.source.equivMap C.embed
  let t := R.target.equivMap J.embed
  refine { src := s.symm.trans (R.source.equivMap D.embed)
           tgt := t.symm.trans (R.target.equivMap K.embed)
           factor := ?_, twisted := ?_, stable := ?_ }
  · intro i
    obtain ⟨x,rfl⟩ := s.surjective i
    erw [Equiv.trans_apply, s.symm_apply_apply]
    exact (R.factor_push C J x).trans (R.factor_push D K x).symm
  · intro i
    obtain ⟨x,rfl⟩ := s.surjective i
    erw [Equiv.trans_apply, s.symm_apply_apply]
    exact C.change D e he ha x
  · intro i
    obtain ⟨x,rfl⟩ := t.surjective i
    erw [Equiv.trans_apply, t.symm_apply_apply]
    exact J.change K j (fun _ => rfl) hb x

end Row

omit [SecondCountableTopology A'.X] in
theorem OrbitChart.calibrated (D : OrbitChart A A'' θ θ'') (e : A'.X ≃ₜ* A''.X)
    (h : ∀ z, e (C.e z) = D.e z) : Calibrated e A'.haar A''.haar := by
  refine Calibrated.of_map e.continuous.measurable ?_
  erw [← C.haar, Measure.map_map e.continuous.measurable C.e.continuous.measurable]
  exact (congrArg (Measure.map · A.haar) (funext h)).trans D.haar

end PrincipalCuts

namespace PacketTable
open PrincipalCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {A : LocalGroup.{m}} {T : LocalGroup.{n}} {θ : MulAut A.X}
    (C : OrbitChart A (D.gl x).glGroup θ (D.gl x).twist)
    (J : OrbitChart T (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]

namespace Transfers
variable (D x) in
/-- The image of a fixed family of rational transfer equations at a packet key. -/
def chartRows (rows : Set (Row A T θ)) : D.PrincipalRows x := Row.push C J '' rows

theorem presents_chartRows (rows : Set (Row A T θ))
    (hm : ∀ f t, (D.L x).matching (D.L x).principal f t ↔
      ∀ R ∈ rows, R.Matches (Hecke.TestFunction.pullback C.e.toHomeomorph f)
        (Hecke.TestFunction.pullback J.e.toHomeomorph (restrict (B.group x) t.val))) :
    D.PresentsRows x (D.chartRows x C J rows) := by
  intro f t
  rw [hm]
  exact ⟨fun h _ ⟨R,hR,he⟩ => he ▸ (R.matches_push C J _ _).mpr (h R hR),
    fun h R hR => (R.matches_push C J _ _).mp (h _ ⟨R,hR,rfl⟩)⟩

end Transfers

namespace GLComparison
variable (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)
    (F : OrbitChart A (D.gl s.original).glGroup θ (D.gl s.original).twist)
    (I : OrbitChart T (connected (B.group s.original)) 1 1)
    [SecondCountableTopology (D.gl s.original).glGroup.X]
    [SecondCountableTopology (connected (B.group s.original)).X]

theorem covers_chartRows (rows : Set (Row A T θ))
    (ha : ∀ z, Y.transport.changeGL (C.e z) = F.e z)
    (hb : ∀ z, connectedMap (B := B) s.packetGroup_eq.symm (J.e z) = I.e z) :
    Y.CoversRows (D.chartRows x C J rows) (D.chartRows s.original F I rows) := by
  rintro _ ⟨R,hR,rfl⟩
  exact ⟨_, ⟨R,hR,rfl⟩, ⟨R.change C J F I Y.transport.changeGL Y.transport.changeGL_twist
    (connectedMap (B := B) s.packetGroup_eq.symm) ha hb⟩⟩

end GLComparison
end PacketTable
end Langlands.Endoscopy.Classification
