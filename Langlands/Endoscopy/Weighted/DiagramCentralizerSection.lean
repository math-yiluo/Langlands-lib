import Langlands.Endoscopy.Weighted.DiagramCentralizerProjection

/-! # The geometric section on the connected centralizer -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry Principal

variable {K : Type*} [Field K]

/-- Multiplicity of the surviving coroot in a normalizer section. -/
def innerPower (m : Prop) (x : Kˣ) : ℕ :=
  if x = 1 then WeilInversion.ambient m else if m ∧ x = -1 then 1 else 0

theorem innerPower_zero {m : Prop} {x : Kˣ} (h : ¬(x = 1 ∨ m ∧ x = -1)) : innerPower m x = 0 := by
  rw [innerPower, ite_eq_right (not_or.mp h).1, ite_eq_right (not_or.mp h).2]

theorem PinnedArgument.Row.innerSign_eq (e : PinnedArgument.Row) (m : Prop) (x : Kˣ)
    (hm : e.multiple ↔ m) : e.innerSign x = (-1 : Kˣ) ^ innerPower m x := by
  simp only [innerSign,innerPower,hm]

namespace RootOrientation.Projection
variable {Λ L I B : Type*} [Group Λ] [Group L] {r : RootOrientation Λ I} {o : RootOrientation L B}
  {pull : Λ →* L} (p : r.Projection o pull) [Fintype B]
  {U J J' M : Type*} [CommGroup U] [Group J] [Group J'] [CommGroup M]
  [MulDistribMulAction L J] [MulDistribMulAction Λ J']
  {j : U →* J} {word : L → J} {t : B → U}
  (d : o.signs.Section (fun b => t b.val) j word)
  (m : J →* J') (hm : ∀ g x, m (pull g • x) = g • m x)
  {n : Λ → J'} (hn : ∀ g, m (word (pull g)) = n g)
  (k : M →* J') (ev : r.pos → Kˣ →* M)
  (e : r.pos → PinnedArgument.Row) (z : r.pos → Kˣ)

/-- An injective projection has either a singleton fibre with a prescribed
label or an empty fibre whose exponent must vanish. -/
theorem inner_labels (hinj : Function.Injective p.index)
    (hzero : ∀ i : r.pos, i.val ∉ Set.range p.index → innerPower (e i).multiple (z i) = 0)
    (hlabel : ∀ (i : r.pos) b, p.index b = i.val →
      m (j (t b)) = k (ev i (-1)) ^ innerPower (e i).multiple (z i)) :
    (p.restriction (t := t) d m hm hn).Labels k (fun i => ev i ((e i).innerSign (z i))) := by
  rw [p.labels_iff]
  intro i
  rw [(e i).innerSign_eq _ _ Iff.rfl,map_pow,map_pow]
  by_cases hi : i.val ∈ Set.range p.index
  · obtain ⟨b,hb⟩ := hi
    have hs : (Finset.univ.filter fun a => p.index a = i.val) = {b} := by
      ext a
      simp [← hb,hinj.eq_iff]
    rw [hs,Finset.prod_singleton,hlabel i b hb]
  · have hs : (Finset.univ.filter fun a => p.index a = i.val) = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun a ha => hi ⟨a,(Finset.mem_filter.mp ha).2⟩
    rw [hs, Finset.prod_empty, map_one, map_one, hzero i hi,pow_zero]

end RootOrientation.Projection

namespace DiagramAmbient
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {F : Type} [Field F] [CharZero F] {ε : D'.X →+ Additive Fˣ}
  (hc : HasDiagramCentralizerRoots C ε) (h : DiagramFolding C) [Fintype D.I]

include hb hc h in
theorem centralizer_coroot {r : Roots C} {j : G.I} (hj : C.centralizerIndex hb hc j = r) :
    C.g (G.datum.coroot j) =
      innerPower (C.multiple r) (C.normValue hb ε r) • (C.corootNorm r).val := by
  have ho := C.orbitAt_val hb r
  have hm := C.multiple_iff ho
  rw [C.corootNorm_eq hb ho,innerPower]
  rcases (C.centralizerIndex_eq hb hc).mp hj with hs|hd
  · have hv := (C.centralizer_single hb hc r).mp ⟨j,hs⟩
    rw [ite_eq_left hv,WeilInversion.ambient,propext hm]
    exact h.single _ _ (fun y => by rw [hs,ho])
  · have hv := (C.centralizer_double hb hc r).mp ⟨j,hd⟩
    have hn : C.normValue hb ε r ≠ 1 := by
      intro he
      have hn : (1 : F) = -1 := by simpa using congrArg Units.val (he.symm.trans hv.2)
      norm_num at hn
    rw [ite_eq_right hn,ite_eq_left hv,one_smul]
    exact h.double _ _ (fun y => by rw [ho]; exact hd y)

variable {Λ L : Type*} [Group Λ] [Group L]
  (a : DiagramRootSymmetry C Λ) (o : RootOrientation L G.I) (pull : Λ →* L)
  (hp : ∀ j, j ∈ o.pos ↔ a.positive (C.centralizerIndex hb hc j).val)
  (ha : ∀ g j y, G.datum.root' (o.act (pull g) j) y = G.datum.root' j (a.act g⁻¹ y))
  [Fintype G.I] {U J J' M : Type*} [CommGroup U] [Group J] [Group J'] [CommGroup M]
  [MulDistribMulAction L J] [MulDistribMulAction Λ J']
  {j : U →* J} {word : L → J} {t : G.I → U}
  (d : o.signs.Section (fun b => t b.val) j word)
  (m : J →* J') (hm : ∀ g x, m (pull g • x) = g • m x)
  {n : Λ → J'} (hn : ∀ g, m (word (pull g)) = n g)
  (k : M →* J') (ev : a.Pos → Fˣ →* M)
  (e : a.Pos → PinnedArgument.Row) (he : ∀ i, (e i).multiple ↔ C.multiple i.val)

include h he in
/-- Transport each centralizer label by the map on cocharacters and evaluate
one orbit sum at minus one in the common coordinates. -/
theorem centralizer_labels (f : D.datum.flip.rootSpan ℤ →+ Additive M)
    (ht : ∀ b v, C.g (G.datum.coroot b) = (v : D.datum.flip.rootSpan ℤ).val →
      m (j (t b)) = k (f v).toMul)
    (hf : ∀ i : a.Pos, (f (C.corootNorm i.val)).toMul = ev i (-1)) :
    ((C.centralizerProjection a o pull hb hc hp ha).restriction (t := t) d m hm hn).Labels k
      (fun i => ev i ((e i).innerSign (C.normValue hb ε i.val))) := by
  apply RootOrientation.Projection.inner_labels _ d m hm hn k ev e (fun i => C.normValue hb ε i.val)
  · exact C.centralizer_index_injective hb hc
  · intro i hi
    rw [propext (he i)]
    exact innerPower_zero (fun e' => hi ((C.centralizer_occurs hb hc i.val).mpr e'))
  · intro i b hb'
    rw [propext (he i)]
    let l := innerPower (C.multiple i.val) (C.normValue hb ε i.val)
    have hx : C.g (G.datum.coroot b) = (l • C.corootNorm i.val).val :=
      C.centralizer_coroot hb hc h (r := i.val) (j := b) hb'
    rw [ht b _ hx, map_nsmul, toMul_nsmul,hf,map_pow]

end DiagramAmbient
end Langlands.Endoscopy.Weighted
