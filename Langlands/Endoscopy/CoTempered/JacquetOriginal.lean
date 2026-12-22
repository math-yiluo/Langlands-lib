import Langlands.Endoscopy.CoTempered.JacquetInduction
import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.ParameterSumProof
import Langlands.Endoscopy.CoTempered.BlockSplit
import Langlands.Endoscopy.CoTempered.InitialWeilMatchProof

/-! # Original ordinary parameter from the two label families -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetInduction
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Matrix JacquetGamma MainDiagram
open scoped Classical
universe u g r i o w t v k a l

section Blocks
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {h : ℕ} (ρ : LRep nonarchimedean (weilSubgroup F E) h) (d : ℕ+)

/-- Diagonal restriction of the tensor product with the Arthur representation
of dimension `d`. The polynomial substitutions are those of `diagonalL`. -/
def deligneBlock : LRep nonarchimedean (weilSubgroup F E) (h * d.val) := by
  let A := GlobalGL.blockRep d ρ
  refine ⟨A.val.comp ((MonoidHom.id _).prod (MonoidHom.snd _ SL₂)),
    A.property.1, A.property.2.1, ?_⟩
  intro i j
  obtain ⟨q, hq⟩ := A.property.2.2 i j
  refine ⟨MvPolynomial.rename Prod.snd q, fun z => ?_⟩
  rw [MvPolynomial.eval_rename]
  have he : entries z ∘ Prod.snd = jointEntries z z := by
    funext ⟨b,x⟩
    cases b <;> rfl
  rw [he]
  exact hq z z

private theorem block (triv : ∀ z, ρ.val (1,z) = 1) :
    SimConj (pieceValue ⟨_,deligneBlock ρ d⟩) (blockEntry F E ρ 0 d) := by
  apply simConj_blockEntry_of_formula (ω := fun w => (ρ.val (w,1)).val) _ (SimConj.refl _)
  intro w z i j a b
  have hw : ρ.val (w,z) = ρ.val (w,1) := by
    calc
      _ = ρ.val ((w,1) * (1,z)) := by simp
      _ = _ := by rw [map_mul,triv,mul_one]
  change (tensorGL (ρ.val (w,z),GlobalGL.arthurHom d z)).val _ _ = _
  rw [hw,tensorGL_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,zpow_zero,one_mul]
  rfl

private theorem blockTrace (triv : ∀ z, ρ.val (1,z) = 1) (w : weilSubgroup F E) (z : SL₂) :
    character (deligneBlock ρ d) (w,z) =
      trace (ρ.val (w,1)).val * trace (GlobalGL.arthurHom d z).val := by
  refine ((block ρ d triv).trace_eq (w,z)).trans ?_
  rw [blockEntry_eq_kronecker, zpow_zero, one_smul, trace_kronecker]
  rfl

end Blocks

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok}
    (U : c.blocks.WeilFamily)

local notation "O₀" => c.mark.ordinary
local notation "F₀" => c.X.D.factors

private theorem matchLine {n : ℕ} (β : weilSubgroup (F₀).F (F₀).E →* ComplexGL n)
    {b : W} (simple : (matrixObject β).IsIrreducible)
    (lab : matrixConstituents β = {c.blocks.basis b}) (mem : b ∈ Set.range c.blocks.label) :
    SimConj (fun w => (β w).val) (fun w => ((U.rep b).val (w,1)).val) := by
  obtain ⟨j,rfl⟩ := mem
  have h := U.realizes j
  have e : wdWeil (artinNorm (F₀).F (F₀).E) (U.rep (c.blocks.label j)) =
      (U.rep (c.blocks.label j)).val.comp (MonoidHom.inl _ SL₂) := by
    ext x : 1
    let ρ := U.rep (c.blocks.label j)
    let z := (artinNorm (F₀).F (F₀).E).diagonal x
    change ρ.val (x,z) = ρ.val (x,1)
    have eq : (x,z) = (x,1) * (1,z) := by simp
    rw [eq, map_mul, h.trivial, mul_one]
  have a := h.simple
  have t := h.class_eq
  rw [e] at a t
  exact JacquetOrdinary.conjugate ((initialWeilMatch c.blocks.basis simple a lab t).mpr rfl)

private theorem selfTrace {Γ : Type*} [Group Γ] {D : ConjugationData Γ} {n : ℕ}
    {β : Γ →* ComplexGL n} (hd : IsConjugateSelfDual D β) (w : Γ) :
    trace (β w).val = trace (β ((D.c w)⁻¹)).val := by
  obtain ⟨A,hA⟩ := hd
  rw [← trace_units_conj A,hA,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,trace_transpose,map_inv]

set_option maxHeartbeats 800000 in
/-- At an occurring label the character of the chosen representative is
the character of the residual block on the norm graph, independently of
the Deligne argument. Thus it is fixed by reflection. -/
theorem dualAt {b : W} (mem : b ∈ Set.range c.blocks.label) :
    IsConjugateSelfDual ((weilAction (F₀).lift).prodTrivial SL₂) (U.rep b).val := by
  obtain ⟨j,rfl⟩ := mem
  let ρ := U.rep (c.blocks.label j)
  let β := wdWeil (artinNorm (F₀).F (F₀).E) (c.blocks.block j).φ
  have hw (w z) : trace (ρ.val (w,z)).val = trace (β w).val := by
    let d := (artinNorm (F₀).F (F₀).E).diagonal w
    exact ((U.realizes j).trace w z).trans
      (((U.realizes j).trace w d).symm.trans (U.agrees j w d))
  have hd : IsConjugateSelfDual (weilAction (F₀).lift) β := by
    have h := c.blocks.dual j
    generalize (F₀).lift = q at h ⊢
    cases q <;> exact h
  have he : lClassOf ρ = lClassOf (reflect (F₀).lift ρ) := by
    have ss := (completeReducibility (F₀).F (F₀).E (c.X.dim (c.blocks.label j))).1
    apply class_eq_of_character_eq (ss _) (ss _)
    rintro ⟨w,d⟩
    rw [reflect_character]
    have ha : arg (F₀).lift (w,d) = (((weilAction (F₀).lift).c w)⁻¹,d⁻¹) := by
      generalize (F₀).lift = q
      cases q <;> rfl
    rw [ha, character, character, hw, hw]
    exact selfTrace hd w
  obtain ⟨g,hg⟩ := Quotient.exact he
  refine ⟨g,fun z => ?_⟩
  have hz := congrArg Units.val (hg z)
  generalize (F₀).lift = q at hz ⊢
  cases q <;> exact hz

set_option maxHeartbeats 800000 in
/-- The parameter of the tempered tail is a sum of untwisted Deligne blocks.
Only labels occurring on that tail are compared with the residual parameter. -/
theorem temperedShape {L : TableLabels B W}
    (A : TemperedBlockLabels L c.blocks.basis (O₀).key (O₀).coord)
    (pres : B.Presents (O₀).key) (good : (B.P (O₀).key).bad = 0)
    (supp : ∀ j, (L.label (O₀).key j).1 ∈ Set.range c.blocks.label) :
    ∃ Δ, InitialFamilyShape (F₀).F (F₀).E (O₀).φ U.rep Δ := by
  let I := (B.P (O₀).key).I
  let b : I → W := fun j => (L.label (O₀).key j).1
  let d : I → ℕ+ := fun j => (L.label (O₀).key j).2.toPNat'
  let pieces : I → Piece (F₀).F (F₀).E := fun j => ⟨_,deligneBlock (U.rep (b j)) (d j)⟩
  let names : I → W × ℤ × ℕ+ := fun j => (b j,0,d j)
  let M : Multiset I := Finset.univ.val
  have hm : Realizes (O₀).φ (M.map pieces) := by
    apply ((parameterSum (M.map pieces) _).2 (fun σ => (completeReducibility _ _ _).1 σ) _).mpr
    rintro ⟨v,z⟩
    obtain ⟨w,rfl⟩ := (O₀).coord.move.surjective v
    obtain ⟨ψ,hψ,tr⟩ := (O₀).parameter
    obtain ⟨σ,hσ,hs⟩ := pres.1
    obtain ⟨g,hg⟩ := Quotient.exact (hψ.trans hσ.symm)
    have ht : trace (ψ.val ((w,z),1)).val = trace (σ.val ((w,z),1)).val := by
      have eq := congrArg Units.val (hg ((w,z),1))
      simp only [Units.val_mul] at eq
      rw [← trace_units_conj g,eq,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
    rw [tr,hs] at ht
    refine ht.trans ?_
    simp only [ECR.Parameter.blocks,ECR.Catalog.expand,good,Multiset.map_zero,zero_add,add_zero,
      Multiset.map_map,Function.comp_def]
    apply congrArg Multiset.sum
    refine Multiset.map_congr rfl fun j _ => ?_
    have ht' := (matchLine.{u,g,r,i,o,w,t,v,k,a,l} (c := c) (b := b j) U (A.base j)
      (A.simple j) (A.label j) (supp j)).trace_eq ((O₀).coord.move w)
    refine (A.trace_eq j w z 1).trans ?_
    refine (congrArg (fun x => x * trace (GlobalGL.arthurHom (d j) z).val) ht').trans ?_
    exact (blockTrace (U.rep (b j)) (d j) (U.trivial (b j)) ((O₀).coord.move w) z).symm
  refine ⟨(M.map names).map initialLabel,(initialFamilyShape_iff_presents _ _ _).mpr ?_⟩
  exact Presents.map_of_mem pieces names (fun i _ => block _ (d i) (U.trivial (b i)))
    ((realizes_iff_presents _ _).mp hm)

/-- The data from the original packet needed for the full Jacquet ascent.
Both segment labels use the same Weil class, with opposite twists. -/
def Original.ofLabels {L : TableLabels B W}
    (inf : Infinitesimal (F₀)) (Z : InitialSegmentLabels c)
    (A : TemperedBlockLabels L c.blocks.basis (O₀).key (O₀).coord)
    (pres : B.Presents (O₀).key) (good : (B.P (O₀).key).bad = 0)
    (supp : ∀ j, (L.label (O₀).key j).1 ∈ Set.range c.blocks.label)
    (lines : ∀ s ∈ c.mark.hnt.m₀, Z.f s.ρ ∈ Set.range c.blocks.label) :
    Original.{u,g,r,i,o,w,t,v,k,a,l} c U := by
  let tail := temperedShape.{u,g,r,i,o,w,t,v,k,a,l} (c := c) U A pres good supp
  have hc (s) (hs : s ∈ c.mark.hnt.m₀) :
      SimConj (fun w => ((O₀).weil s.ρ w).val) (fun w => ((U.rep (Z.f s.ρ)).val (w,1)).val) :=
    matchLine.{u,g,r,i,o,w,t,v,k,a,l} (c := c) U ((O₀).weil s.ρ) ((O₀).simple s.ρ)
      (Z.label s hs) (lines s hs)
  refine ⟨inf,tail.choose,tail.choose_spec,(fun s => JacquetSegments.label (Z.f s.ρ) s),
    (fun s => JacquetSegments.reflected (Z.f s.ρ) s), ?_, ?_⟩
  · exact fun s hs => (O₀).segment_simConj hs (hc s hs)
  · intro s hs
    apply (O₀).segment_reflect_simConj hs (hc s hs)
    have hd := dualAt.{u,g,r,i,o,w,t,v,k,a,l} (c := c) U (lines s hs)
    generalize (F₀).lift = q at hd ⊢
    cases q <;> exact hd

end Langlands.Endoscopy.CoTempered.JacquetInduction
