import Langlands.Stabilization.Geometric.UnipotentInsertedVisibility

/-! # Finite matching without unit transfer at the original exceptional bound -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe w u v

namespace Langlands.Endoscopy.Global.MatchingFamily

variable {ι : Type w} {A B : OrbitalFamily.{w,u,v} ι} (M : MatchingFamily A B)
    {V W : Finset ι}

/-- Joint span of pairs of pure tensors whose corresponding blocks match. -/
def finitePairs (V : Finset ι) : Submodule ℂ (A.At V × B.At V) :=
  Submodule.span ℂ {p | ∃ (x : ∀ i : V, A.Local i) (y : ∀ i : V, B.Local i),
    (∀ i : V, M.MatchesLocal i (x i) (y i)) ∧ p = (PiTensorProduct.tprod ℂ x,PiTensorProduct.tprod ℂ y)}

theorem finitePairs_match {p : A.At V × B.At V} (hp : p ∈ M.finitePairs V) :
    M.MatchesAt V p.1 p.2 := by
  intro j
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨x,y,hxy,rfl⟩ := h
    exact M.matchesAt_tprod hxy j
  | zero => simp
  | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,map_add,ha,hb]
  | smul z a _ ha => exact (map_smul _ z a.2).trans ((congrArg (z • ·) ha).trans (map_smul _ z a.1).symm)

theorem finitePairs_exists (h : ∀ i : V, (M.atPlace i).ExistsMatches) (x : A.At V) :
    ∃ y, (x,y) ∈ M.finitePairs V := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod z a =>
    choose b hb using fun i : V => h i (a i)
    refine ⟨z • PiTensorProduct.tprod ℂ b,?_⟩
    exact Submodule.smul_mem (M.finitePairs V) z (show (PiTensorProduct.tprod ℂ a,
      PiTensorProduct.tprod ℂ b) ∈ M.finitePairs V from Submodule.subset_span ⟨a,b,hb,rfl⟩)
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,Submodule.add_mem _ ha hb⟩

theorem finitePairs_insert (h : V ⊆ W) (a : ∀ i, A.Local i) (b : ∀ i, B.Local i)
    (hab : ∀ i ∈ W, i ∉ V → M.MatchesLocal i (a i) (b i))
    {p : A.At V × B.At V} (hp : p ∈ M.finitePairs V) :
    (transition a h p.1,transition b h p.2) ∈ M.finitePairs W := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x,y,hxy,rfl⟩ := hp
    refine Submodule.subset_span ⟨extend a x,extend b y,?_,?_⟩
    · intro i
      by_cases hi : i.val ∈ V
      · simpa only [extend,dite_eq_left hi] using hxy ⟨i.val,hi⟩
      · simpa only [extend,dite_eq_right hi] using hab i i.property hi
    · simp only [transition_tprod]
  | zero =>
    simp only [Prod.fst_zero,Prod.snd_zero,map_zero]
    exact (M.finitePairs W).zero_mem
  | add p q _ _ hp hq =>
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact Submodule.add_mem _ hp hq
  | smul z p _ hp =>
    change (transition a h (z • p.1),transition b h (z • p.2)) ∈ M.finitePairs W
    rw [map_smul,map_smul]
    exact Submodule.smul_mem _ z hp

end Langlands.Endoscopy.Global.MatchingFamily

namespace Langlands.Stabilization.Geometric.RealizedTransfer

open Descent.BasisTransport
variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} {c : ProperClass S V} (A : RealizedTransfer D c)

theorem local_exists (H : A.data.matrix.LocalTransfer) (i : Block F) :
    (A.data.matrix.family.atPlace i).ExistsMatches := by
  intro f
  cases i with
  | none =>
    obtain ⟨g,hg⟩ := H.joint f
    exact ⟨g,(A.data.matrix.jointMatch_iff f g).mp hg⟩
  | some p =>
    obtain ⟨g,hg⟩ := H.finite p f
    exact ⟨g,(A.data.matrix.finiteMatch_iff p f g).mp hg⟩

theorem finite_match (H : A.data.matrix.LocalTransfer) (hs : Function.Surjective A.src)
    (f : T.space) : ∃ x y, A.src x = f ∧ (x,y) ∈ A.data.matrix.family.finitePairs (blocks V) := by
  obtain ⟨x,rfl⟩ := hs f
  obtain ⟨y,hy⟩ := A.data.matrix.family.finitePairs_exists (fun i => A.local_exists H i) x
  exact ⟨x,y,rfl,hy⟩

theorem finite_eval (hr : A.ProductRows)
    {p : A.setup.source.At V × A.setup.target.At V}
    (hp : p ∈ A.data.matrix.family.finitePairs (blocks V)) (d : ↥A.basis.Δ) :
    A.basis.endoscopic d.val (A.tgt p.2) = imageForm D (A.image d) (A.src p.1) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x,y,hxy,rfl⟩ := hp
    refine (hr x y hxy d).trans ?_
    cases A.image d with
    | none => rfl
    | some b => exact ((transferRows D).2.2.1 b _).symm
  | zero => simp
  | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,map_add,ha,hb]
  | smul z a _ ha =>
    change A.basis.endoscopic d.val (A.tgt (z • a.2)) = imageForm D (A.image d) (A.src (z • a.1))
    rw [map_smul,map_smul,map_smul,map_smul,ha]

/-- On a finite set use local transfer and pure rows alone. Matching of
units outside this set is unnecessary. -/
theorem finite_basis (H : A.data.matrix.LocalTransfer) (hr : A.ProductRows)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F)) :
    (A.auxiliary hR hQ hP).MatchesBasis := by
  refine fun f (g : A.tests.space) (hg : A.Match f g) (d : ↥A.basis.Δ) => ?_
  obtain ⟨x,y,rfl,hxy,hy⟩ := hg
  obtain ⟨b,hb⟩ := A.data.matrix.family.finitePairs_exists (fun i => A.local_exists H i) x
  have hm : IsTransferAt A.data V x b := ⟨A.good,A.data.matrix.family.finitePairs_match hb⟩
  have eq : A.basis.stablyNull.mkQ (A.tgt y) = A.basis.stablyNull.mkQ (A.tgt b) :=
    A.compatible.eq_of_match rfl hxy hm
  have hz : A.basis.endoscopic d.val (g - A.tgt b) = 0 :=
    d.property ((Submodule.Quotient.eq _).mp (((Submodule.Quotient.eq _).mpr hy).trans eq))
  rw [map_sub,sub_eq_zero] at hz
  exact hz.trans ((A.finite_eval hr hb d).trans ((imageForm_apply _ _).trans (image_eval _ _)))

end Langlands.Stabilization.Geometric.RealizedTransfer
