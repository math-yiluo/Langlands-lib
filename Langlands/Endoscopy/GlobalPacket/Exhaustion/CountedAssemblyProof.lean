import Langlands.Endoscopy.GlobalPacket.AdjointSelection
import Langlands.Endoscopy.GlobalPacket.EvenOrbit
import Langlands.Endoscopy.GlobalPacket.Exhaustion.BlockModelsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.CountedAssembly
import Langlands.Endoscopy.GlobalPacket.Exhaustion.DiscreteRangeProof

/-! # From the adjoint cut to the assembled, counted fibres -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet Parameter.GlobalGL
universe u v r w m n q b d

private theorem product_nontrivial {A I : Type} [Group A] [TopologicalSpace A]
    {P : UnitaryFactors.{w} A I} (R : P.Product) : Nontrivial R.V := by
  let x : P.Family := ⟨P.unit, ∅, fun _ _ => rfl⟩
  have h : ⟪R.vec x, R.vec x⟫_ℂ = 1 := by
    rw [R.pairing]
    change (∏ᶠ i, ⟪P.unit i, P.unit i⟫_ℂ) = 1
    simp [inner_self_eq_norm_sq_to_K, P.normalized]
  refine ⟨R.vec x, 0, fun he => ?_⟩
  simp [he] at h

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {σ : HeckeData.Symmetries F X.G}

private theorem orbit_self (i : Place F) (A : PlaceModel.{w} X i) : A ∈ orbitLabel X σ i A := by
  cases i with
  | inl _ => exact ⟨LinearIsometryEquiv.refl ℂ _, Or.inl fun _ _ => rfl⟩
  | inr _ => exact ⟨LinearEquiv.refl ℂ _, Or.inl fun _ _ => rfl⟩

private theorem orbit_symm (hσ : LocalInvolutions X.D σ X.U.K) {i : Place F}
    {A B : PlaceModel.{w} X i} (h : B ∈ orbitLabel X σ i A) : A ∈ orbitLabel X σ i B := by
  cases i <;> simp only [orbitLabel, Set.mem_ofPred_eq] at h ⊢
  all_goals
    obtain ⟨e,he⟩ := h
    refine ⟨e.symm, ?_⟩
    rcases he with he|he
    · left
      intro g x
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
    · right
      intro g x
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply, hσ.involutive _ g]

private theorem orbit_trans (hσ : LocalInvolutions X.D σ X.U.K) {i : Place F}
    {A B C : PlaceModel.{w} X i} (h : B ∈ orbitLabel X σ i A) (k : C ∈ orbitLabel X σ i B) :
    C ∈ orbitLabel X σ i A := by
  cases i <;> simp only [orbitLabel, Set.mem_ofPred_eq] at h k ⊢
  all_goals
    obtain ⟨e,he⟩ := h
    obtain ⟨f,hf⟩ := k
    refine ⟨e.trans f, ?_⟩
    rcases he with he|he <;> rcases hf with hf|hf
    · exact Or.inl fun g x => (congrArg f (he g x)).trans (hf _ _)
    · exact Or.inr fun g x => (congrArg f (he g x)).trans (hf _ _)
    · exact Or.inr fun g x => (congrArg f (he g x)).trans (hf _ _)
    · left
      intro g x
      have hh := (congrArg f (he g x)).trans (hf _ _)
      rw [hσ.involutive _ g] at hh
      exact hh

section
variable [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]

theorem LocalPacket.genuine_of_realizes {M : LocalPacket.{v,w+1,r,0,0,w} X}
    {π : M.Actions σ} (h : M.Realizes π) : M.Genuine π := by
  obtain ⟨P,A,hc,hr⟩ := h
  refine ⟨?_, P,A,hc,hr,?_,?_⟩
  · intro a
    obtain ⟨_,R,B,he,_⟩ := hr a
    rw [he]
    exact product_nontrivial R
  · intro i a he
    have hu := (P.R i a).norm_unit
    simp [he] at hu
  · intro p hp a ha
    rw [P.spherical p hp a ha]
    exact Submodule.subset_span (Set.mem_singleton _)

end

variable {E : Type} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)]
    {N : ℕ} {c : E ≃+* E} {T : Target F N E c} {s : Blocks c} {hd : degree s.sum = N}

namespace CountedPacket

variable (B : CountedPacket.{v,r,w,m,n,q} X σ T s hd)

/-- The corrected comparison on all lifts suffices when the chosen lifts act
by the prescribed block signs. -/
theorem compares_of_adjoint (A : Adjoint.Model s B.adj.basis)
    (hc : Adjoint.Comparison.{0,0,m,n,v,w+1,r} A B.adj.root B.signs)
    (hl : ∀ x hx, A.Lift x (B.adj.lift x hx)) : B.Compares :=
  fun x hx => (hc.1 x _ (hl x hx)).1

/-- With an intertwining isomorphism, possibly twisted by the given involution,
no change of label is possible. The occurrences can be in different packets. -/
theorem label_eq_iff (hσ : LocalInvolutions X.D σ X.U.K)
    (B' : CountedPacket.{v,r,w,m,n,q} X σ T s hd) (i : Place F)
    (a : (B.P i).Occ) (b : (B'.P i).Occ) :
    (B.P i).label a = (B'.P i).label b ↔
      B'.models.atPlace i b ∈ orbitLabel X σ i (B.models.atPlace i a) := by
  rw [B.labels, B'.labels]
  constructor
  · intro he
    rw [he]
    exact orbit_self _ _
  · intro h
    exact Set.Subset.antisymm (fun _ k => orbit_trans hσ (orbit_symm hσ h) k)
      (fun _ k => orbit_trans hσ h k)

/-- Swapping two distinct labels while retaining the first action violates
compatibility with that action. -/
theorem swap_obstruction (i : Place F) (a b : (B.P i).Occ)
    (hne : (B.P i).label a ≠ (B.P i).label b) :
    (B.P i).label b ≠ orbitLabel X σ i (B.models.atPlace i a) := by
  rw [← B.labels i a]
  exact Ne.symm hne

private theorem cut_test (hc : B.Compares) (a : B.Occ) : B.Cut a ↔
    ∀ x, T.Legal s x → Test (R := B.R) B.D a.val x := by
  unfold Cut
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [hc x hx, test_iff B.D a.val B.signs]

private theorem cut_full (hc : B.Compares) (a : B.Occ) (h : T.connected = false) :
    B.Cut a ↔ Selected B.D a.val B.signs := by
  rw [B.cut_test hc, selected_iff]
  simp [Target.Legal,h]

private theorem cut_plus (hc : B.Compares) (a : B.Occ) (h : T.connected = true) :
    B.Cut a ↔ ∀ x : s.family.plus, Test (R := B.R) B.D a.val x.val := by
  rw [B.cut_test hc]
  exact ⟨fun f x => f x.val (fun _ => x.property), fun f x hx => f ⟨x,hx h⟩⟩

private theorem det_odd (s : Blocks c) (hd : degree s.sum = N) (h : Odd N) :
    s.family.det (z s.Index) = 1 := by
  obtain ⟨k,hk⟩ := h
  rw [s.det_z, hd, hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add, Nat.cast_one]

private theorem det_even (s : Blocks c) (hd : degree s.sum = N) (h : Even N) :
    s.family.det (z s.Index) = 0 := by
  obtain ⟨k,hk⟩ := h
  rw [s.det_z, hd, hk, Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem cut_rows (hr : SelectionTestStatement.{0,v,0,w+1,r}) (hc : B.Compares) (a : B.Occ) :
    B.Cut a ↔ B.Rows a := by
  cases T with
  | oddSO | mok =>
    rw [B.cut_full hc a rfl]
    exact (hr B.D a.val B.signs).1
  | sp h _ _ =>
    have hz := det_odd s hd h
    rw [B.cut_plus hc a rfl, ← selectedSp_iff B.D a.val B.signs,
      selectedSp_full _ _ _ hz]
    exact (hr B.D a.val B.signs).1
  | evenSO h _ _ _ =>
    have hz := det_even s hd h
    rw [B.cut_plus hc a rfl, ← selectedEven_iff B.D a.val B.signs hz]
    exact (hr B.D a.val B.signs).2 hz

variable [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]

private theorem count_rows (hb : BlockModelsStatement.{v,w+1,r,w,w+1})
    (hr : SelectionTestStatement.{0,v,0,w+1,r}) (ho : EvenOrbitStatement.{0})
    (π : B.packet.Actions σ) :
    (B.canonical π).Counts.{v,w+1,r,w,w+1} B.Rows (T.multiplicity s) := by
  have H := hb hr ho (X := X) (σ := σ)
  cases T with
  | oddSO =>
    simp only [Target.multiplicity, Target.outer, Bool.false_eq_true, false_and, ↓reduceIte]
    exact (H.1 (B.block π)).1
  | sp h _ _ =>
    simp only [Target.multiplicity, Target.outer, Bool.false_eq_true, false_and, ↓reduceIte]
    exact ((H.1 (B.block π)).2.1 (B.paired rfl) (det_odd s hd h)).1
  | evenSO h _ _ _ =>
    simp only [Target.multiplicity, Target.outer, true_and]
    exact ((H.1 (B.block π)).2.2 (B.paired rfl) (det_even s hd h) (hd.symm ▸ h)).1
  | mok data =>
    simp only [Target.multiplicity, Target.outer, Bool.false_eq_true, false_and, ↓reduceIte]
    exact (H.2 data (B.block π) (fun p a ha => (B.split (.inr p) ⟨a,ha⟩).1)).1

theorem count (hb : BlockModelsStatement.{v,w+1,r,w,w+1})
    (hr : SelectionTestStatement.{0,v,0,w+1,r}) (ho : EvenOrbitStatement.{0})
    (hc : B.Compares) (π : B.packet.Actions σ) (hg : B.packet.Genuine π) : B.Count π := by
  have h := B.count_rows hb hr ho π
  have he : B.Cut = B.Rows := funext fun a => propext (B.cut_rows hr hc a)
  refine ⟨rfl, he.symm ▸ h, B.cut_rows hr hc, ?_, hg.1, fun a i => B.labels i _, ?_⟩
  · rw [h.2.1]
    unfold Target.multiplicity
    split <;> decide
  · exact fun i hi a => (B.split i hi).2.2 (a.val.occ i)

/-- In each fibre of the tuple of representation orbits one can number the
copies without changing either the occurrence or the integrated action. -/
theorem orbit_count (hc : B.Compares) (π : B.packet.Actions σ) (hπ : B.packet.Realizes π)
    (y : ∀ i, Set (PlaceModel.{w} X i)) :
    ∃ e : {i : (B.canonical π).Index // i.2.val.val.label = y} ≃
      Fin (T.multiplicity s) × {a : B.Occ // B.Cut a ∧ a.val.label = y},
      ∀ i, (e i).2.val = i.val.2.val ∧ (B.canonical π).rep i.val = π (e i).2.val := by
  have h := (B.count blockModels selectionTest evenOrbit hc π
    (LocalPacket.genuine_of_realizes hπ)).2.1
  let f := Fintype.equivFinOfCardEq h.2.1
  refine ⟨{
    toFun := fun i => (f i.val.1, ⟨i.val.2.val, (h.1 _).mp i.val.2.property, i.property⟩)
    invFun := fun i => ⟨(f.symm i.1, ⟨i.2.val, (h.1 _).mpr i.2.property.1⟩), i.2.property.2⟩
    left_inv := fun i => Subtype.ext (Prod.ext (f.symm_apply_apply i.val.1) rfl)
    right_inv := fun i => Prod.ext (f.apply_symm_apply i.1) rfl }, fun _ => ⟨rfl,rfl⟩⟩

end CountedPacket

section Family

variable {C : CuspidalData.{u}} (S : Source T C)
  (G : HeckeSimple F E C N) (M : LinearParameters C N → LocalPacket.{v,w+1,r,0,0,w} G.X)
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
  [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
  (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) {J : Type} (Y : HeckeSystem G.X J)
  (rows : LinearParameters C N → Y.Classes)

private theorem transport_count (hb : BlockModelsStatement.{v,w+1,r,w,w+1})
    (hr : SelectionTestStatement.{0,v,0,w+1,r}) (ho : EvenOrbitStatement.{0})
    (B : CountedPacket.{v,r,w,m,n,q} G.X G.σ T s hd) (hc : B.Compares)
    (L : LocalPacket.{v,w+1,r,0,0,w} G.X) (he : L = B.packet) (π : L.Actions G.σ)
    (hg : L.Genuine π) : ∃ τ : B.packet.Actions G.σ, B.packet.Genuine τ ∧
      L.model π = B.canonical τ ∧ B.Count τ := by
  subst L
  exact ⟨π,hg,rfl,B.count hb hr ho hc π hg⟩

private theorem no_copies (hp : ProperComparison.{u,v,r,w,b,d} S G M H Y rows)
    (ψ : LinearParameters C N) (hψ : S.Proper ψ) : IsEmpty (M ψ).C :=
  (hp ψ hψ (G.X.V ∪ (M ψ).S₀) Finset.subset_union_left Finset.subset_union_right).1

private theorem counted_family (hd' : DiscreteRangeStatement.{u})
    (hb : BlockModelsStatement.{v,w+1,r,w,w+1})
    (hr : SelectionTestStatement.{0,v,0,w+1,r}) (ho : EvenOrbitStatement.{0})
    (hf : PresentedFamily.{u,v,r,w,m,n,q} S G M)
    (hp : ProperComparison.{u,v,r,w,b,d} S G M H Y rows)
    (π : ∀ ψ, (M ψ).Actions G.σ) (hπ : ∀ ψ, (M ψ).Realizes (π ψ)) :
    CountedFamily.{u,v,r,w,m,n,q} S G M π := by
  have hg : ∀ ψ, (M ψ).Genuine (π ψ) := fun ψ => LocalPacket.genuine_of_realizes (hπ ψ)
  refine ⟨hg, fun ψ => ⟨?_, ?_⟩⟩
  · intro hψ
    obtain ⟨a,B,hc,he⟩ := hf.2.1 ψ hψ
    obtain ⟨τ,hg',he',hc'⟩ := transport_count G hb hr ho B hc (M ψ) he (π ψ) (hg ψ)
    exact ⟨a,B,τ,hc,he,hg',he',hc'⟩
  · intro hψ
    have hempty : IsEmpty (M ψ).C := by
      rcases (hd' S ψ).2.2.1 with h|h|h
      · exact (hψ h).elim
      · exact no_copies S G M H Y rows hp ψ h
      · exact hf.2.2 ψ h
    exact ⟨hempty, ⟨fun i => hempty.false i.1⟩⟩

omit [CompactSpace (AdeleQuotient E)] in
private theorem inside_zero (O : LinearParameters C N → OccurrenceModel.{v,w+1,r,0,0,w} G.X G.σ)
    (ha : Assembled G O) (ψ : LinearParameters C N) (hi : IsEmpty (O ψ).Index) :
    G.inside ψ = ⊥ := by
  obtain ⟨U,hu,_⟩ := ha.2.2
  apply eq_bot_iff.mpr
  intro x hx
  have hx' : x ∈ Set.range (fun y : (O ψ).space => U.symm (lp.single 2 ψ y)) := by
    rw [hu ψ]
    exact hx
  obtain ⟨y,rfl⟩ := hx'
  have hy : y = 0 := lp.ext (funext fun i => (hi.false i).elim)
  change U.symm (lp.single 2 ψ y) ∈ _
  rw [hy, lp.single_zero, map_zero]
  exact zero_mem _

private theorem conclude (hd' : DiscreteRangeStatement.{u})
    (hb : BlockModelsStatement.{v,w+1,r,w,w+1})
    (hr : SelectionTestStatement.{0,v,0,w+1,r}) (ho : EvenOrbitStatement.{0})
    (hf : PresentedFamily.{u,v,r,w,m,n,q} S G M)
    (hp : ProperComparison.{u,v,r,w,b,d} S G M H Y rows)
    (D₀ : HeckeDiscrete G.X) (π : ∀ ψ, (M ψ).Actions G.σ) (hπ : ∀ ψ, (M ψ).Realizes (π ψ))
    (hm : Matched G M H I Y rows π)
    (ha : Assembled { G with D := D₀ } (fun ψ => (M ψ).model (π ψ))) :
    CountedConclusion.{u,v,r,w,m,n,q} S G M H I Y rows D₀ π := by
  have h := counted_family S G M H Y rows hd' hb hr ho hf hp π hπ
  exact ⟨h, hm, ha, fun ψ hψ => inside_zero { G with D := D₀ } _ ha ψ ((h.2 ψ).2 hψ).2⟩

/-- The self-dual pair example has zero copies, no selected index and zero
closed fibre, both for a repeated block and for distinct dual blocks. -/
theorem paired_zero (D₀ : HeckeDiscrete G.X) (π : ∀ ψ, (M ψ).Actions G.σ)
    (hc : CountedConclusion.{u,v,r,w,m,n,q} S G M H I Y rows D₀ π)
    (a : Block C.Class) (h : a.degree + a.degree = N) (he : T.Fits S.seed ∅) :
    let ψ := Source.pairedParameter C a h
    let G₀ := { G with D := D₀ }
    IsEmpty (M ψ).C ∧ IsEmpty ((M ψ).model (π ψ)).Index ∧ G₀.inside ψ = ⊥ := by
  intro ψ G₀
  have hn : ¬ S.Admissible ψ := (discreteRange S ψ).2.2.2.1 (S.paired_proper a h he)
  exact ⟨((hc.1.2 ψ).2 hn).1, ((hc.1.2 ψ).2 hn).2, hc.2.2.2 ψ hn⟩

end Family

theorem countedAssembly : CountedAssemblyStatement.{u,v,r,w,m,n,q,b,d} := by
  intro hd' hb hr ho F _ _ E _ _ _ _ N c T C S G M A _ _ _ _ _ κ H _ _ I J Y rows hf hp hσ
  constructor
  · intro D₀ hs hcov hcompact hother
    have hall : ∀ ψ, (M ψ).Transfers.{v,w+1,r,0,0,w,b,d}
        G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ) H Y (rows ψ) G.σ := by
      intro ψ
      by_cases h : S.Proper ψ
      · exact fun _ _ Z hZ hZ' => Or.inr (hp ψ h Z hZ hZ')
      · exact hother ψ h
    obtain ⟨π,hπ,hm,ha⟩ := hs hcov hσ hcompact M hall
    exact ⟨π,conclude S G M H I Y rows hd' hb hr ho hf hp D₀ π hπ hm ha⟩
  · intro U R Z h hz L V k hk π hπ hm
    refine conclude S G M H I Y rows hd' hb hr ho hf hp G.D π hπ hm ?_
    let _ := h.height
    refine U.assemble U.packet U.matching U.equivalence U.sum U.hecke U.projection U.partition
      U.levels U.discrete U.fixed U.jointTrace U.ordinary U.split U.exhaustion U.multiplicity
      G h.injective h.exhaustive h.frame.common h.characters h.full h.frame.spectrum H h.ordinary
      I R Y Z (fun ψ => (M ψ).model (π ψ)) V k hk ?_
    intro ψ
    have ht := G.P.t_nonneg ψ
    exact ⟨h.trace _ ht, h.classes _ ht, h.comparison _ ht, hz ψ ▸ hm ψ⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
