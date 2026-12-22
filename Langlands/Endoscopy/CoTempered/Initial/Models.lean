import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.InitialJacquetProof
import Langlands.Endoscopy.CoTempered.TableDetects

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General
open scoped Classical

universe u t v k i g r o w a f
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (Y : F.TopologicalData)

theorem JacquetExpansion.empty {G : Type g} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {U : Type a} (C : letI := Y.topology; ClassicalParabolics F.Carrier G)
    (π : SmoothRep.{0,g,r} ℂ G) (m : ℕ) (s : ℝ) :
    letI := Y.topology
    ∀ (ρ : GeneralLinear.SupercuspidalRep.{u,r} (F := F.Carrier) (n := m)),
    IsUnitarizable ρ.obj.representation →
    JacquetExpansion.{u,g,r,a,f} Y C π m s (0 : U →₀ ℕ) := by
  let := Y.topology
  intro ρ hρ
  by_cases h : ∃ (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
      (C.levi P hP).k = m
  · obtain ⟨P,hP,hm⟩ := h
    subst m
    right
    refine ⟨P,hP,rfl,ρ,hρ,PEmpty.{f+1},∅,PEmpty.elim,PEmpty.elim,PEmpty.elim,by simp,?_⟩
    intro j
    exact j.elim
  · left
    exact ⟨fun P hP he => h ⟨P,hP,he⟩,rfl⟩

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}

theorem TableJacquetData.expansion_of_almost (x : TableIrr B)
    (C : letI := Y.topology; ClassicalParabolics F.Carrier (B.Y.group x.1).X)
    (J : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) :
    letI := Y.topology
    letI := LocalGroup.isNonarchimedean (B.Y.group x.1)
    ∀ (N : TableJacquetData B F.Carrier W), N.Actual J → N.LeviMatch x.1 C →
    IsAlmostSupercuspidal C ((B.Y.group x.1).model x.2) →
    ∀ (b : W) (d : ℕ) (s : ℝ), 0 < N.rank b → s ≠ 0 →
    ∀ (ρ : GeneralLinear.SupercuspidalRep.{u,r} (F := F.Carrier) (n := N.rank b)),
    IsUnitarizable ρ.obj.representation → N.seg b d = Y.segmentFactor ρ.obj s →
    JacquetExpansion.{u,g,r,max (r+1) g v,f} Y C ((B.Y.group x.1).model x.2) (N.rank b) s
      (J b d (Finsupp.single x 1)) := by
  let := Y.topology
  let := LocalGroup.isNonarchimedean (B.Y.group x.1)
  intro N hJ hC hπ b d s hr hs ρ hρ hseg
  have hz : J b d (Finsupp.single x 1) = 0 := by
    ext y
    rw [Finsupp.zero_apply]
    by_contra hn
    obtain ⟨L,hL,hocc⟩ := N.exists_occurs_of_coeff_pos hJ hr (Nat.pos_of_ne_zero hn)
    obtain ⟨hP,he⟩ := hC.maximal _ _ L hr hL
    apply hs
    refine JacquetTwistOccurs.exponent_zero Y (m := N.rank b) ?_ hπ
    refine ⟨L.P,hP,?_⟩
    rw [he]
    rw [hseg] at hocc
    exact ⟨rfl,ρ,_,hρ,hocc⟩
  rw [hz]
  exact JacquetExpansion.empty Y C _ _ _ ρ hρ

theorem NegativeModels.expansion {x : TableIrr B} {J : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}
    {dim : W → ℕ} {φ : Multiset (W × ℕ)} (M : NegativeModels Y x J dim φ)
    {G : LocalGroup.{g}} (C : letI := Y.topology; ClassicalParabolics F.Carrier G.X)
    (π : SmoothRep.{0,g,r} ℂ G.X) (hg : B.Y.group x.1 = G) (hc : HEq M.C C)
    (he : HEq ((B.Y.group x.1).model x.2) π) :
    letI := Y.topology
    letI := LocalGroup.isNonarchimedean G
    IsAlmostSupercuspidal C π → ∀ b d, 2 ≤ d → (b,d) ∈ φ → 0 < dim b →
    JacquetExpansion.{u,g,r,max (r+1) g v,f} Y C π (dim b)
      (-(((d : ℝ)-1)/2)) (J b d (Finsupp.single x 1)) := by
  let := Y.topology
  subst G
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq he
  intro hπ b d hd hm hr
  obtain ⟨heq,ρ,hu,hs⟩ := M.segment b d hd hm
  rw [← heq] at hr ⊢
  refine TableJacquetData.expansion_of_almost Y x M.C J M.N M.actual M.levi hπ b d _ hr ?_ ρ hu hs
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

end Langlands.Endoscopy.CoTempered
