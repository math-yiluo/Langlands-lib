import Langlands.Endoscopy.Weighted.RaoLines
import Langlands.Endoscopy.Weighted.CentralProjection.IwasawaVerticesProof
import Langlands.Endoscopy.Weighted.OrdinaryPositivityProof
import Langlands.Endoscopy.Weighted.GradedWallsProof
import Langlands.Endoscopy.Weighted.RaoChambersProof
import Batteries.Tactic.OpenPrivate

/-! # Proof of integral orders and orbit weights from parabolic lines -/

noncomputable section
open Classical Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry Module
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight CentralProjection BasisRestriction

universe t e u v w z

attribute [local instance] twistedHeightTopology

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I : Type} [Fintype I] {S : Finset (I → ℤ)} {G : Type u} [Group G] [TopologicalSpace G]
  {MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine MD.X.left]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Finset E} {a : Submodule ℝ E}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

open private Langlands.Endoscopy.Weighted.Unramified.ordinaryHeight_mul_compact from
  Langlands.Endoscopy.Weighted.OrdinaryPositivityProof

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G} {δ : Torus F I → ℝ≥0}

variable {Ω J : Type} [Fintype Ω]

omit [FiniteDimensional ℝ E] in
/-- Suppose no listed root leaves at a wall and every entering root has label `r`.
The partial sum for `j` grows by the sum over the entering roots if `r = j`,
and is unchanged otherwise. -/
private lemma add_wall {P U V : Finset E} (α : Ω → E) (v : Ω → a) (q : Ω → J) (r j : J)
    (hneg : ∀ i, α i ∉ P) (hl : U \ V ⊆ P) (hq : ∀ i, α i ∈ V \ U → q i = r) :
    (∑ i with q i = j ∧ α i ∈ V, v i) = (∑ i with q i = j ∧ α i ∈ U, v i) +
      (if r = j then ∑ i with α i ∈ V \ U, v i else 0) := by
  have hm (i) (hi : α i ∈ U) : α i ∈ V := by
    by_contra hn
    exact hneg i (hl (Finset.mem_sdiff.mpr ⟨hi,hn⟩))
  by_cases hr : r = j
  · subst j
    rw [ite_eq_left rfl, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hu : α i ∈ U
    · simp [hu,hm i hu]
    by_cases hv : α i ∈ V
    · simp [hu,hv,hq i (Finset.mem_sdiff.mpr ⟨hv,hu⟩)]
    simp [hu,hv]
  · rw [ite_eq_right hr,add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨he,hv⟩ => ⟨he,?_⟩,fun ⟨he,hu⟩ => ⟨he,hm i hu⟩⟩
    by_contra hu
    exact hr ((hq i (Finset.mem_sdiff.mpr ⟨hv,hu⟩)).symm.trans he)

/-- Along a separating chamber path the weighted partial sum of every label
is a natural number at each chamber. -/
private lemma path_order {P T : Finset E} (L : ChamberPath Φ a P T)
    {Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ} {h : G → Finset E → a}
    {α : Ω → E} {c : Ω → ℝ} {q : Ω → J} {ψ : J → I → ℤ} {wt : a →ₗ[ℝ] ℝ} {s : ℝ}
    (hneg : ∀ i, α i ∉ P) (ha : AdjacentHeights Q Φ a P T h α c q ψ wt s) (j : J) :
    ∃ k : ℕ, (k : ℝ) = wt (∑ l with q l = j ∧ α l ∈ T, c l • restrictedRoot a (α l)) := by
  let v (i : Ω) := c i • restrictedRoot a (α i)
  have aux (i : Fin (L.length + 1)) :
      ∃ k : ℕ, (k : ℝ) = wt (∑ l with q l = j ∧ α l ∈ L.chamber i, v l) := by
    induction i using Fin.induction with
    | zero => exact ⟨0,by simp [L.start,hneg]⟩
    | succ i ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨r,d,_,hq,hd,_⟩ := ha _ (L.valid i.castSucc) _ (L.valid i.succ) _ (L.adjacent i)
        (L.leaving i) (L.entering i)
      have hl : L.chamber i.castSucc \ L.chamber i.succ ⊆ P := fun _ hx =>
        (Finset.mem_sdiff.mp (L.leaving i hx)).1
      rw [add_wall α v q r j hneg hl hq, map_add]
      by_cases hr : r = j
      · exact ⟨k+d, by rw [ite_eq_left hr,Nat.cast_add,hk,hd]⟩
      · exact ⟨k,by rw [ite_eq_right hr,map_zero,add_zero,hk]⟩
  simpa only [L.finish] using aux (Fin.last L.length)

/-- The block data of `IwasawaBlocks` give `GradedWalls` for the ordinary
heights, with the line norms evaluated by `OrdinaryPositivityStatement`. -/
private lemma walls_of_blocks (pos : OrdinaryPositivityStatement.{t,e,u,v,w,z})
    {Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ}
    {D : IwasawaFamily G MD ↥(parabolics Φ a)} {π : (rationalCharacters MD →+ ℝ) →ₗ[ℝ] a}
    (φ : M →ₜ* rationalPoints MD) (hm : ∀ m, Q.D.P.i m = D.incl (φ m))
    {P : Finset E} {α : Ω → E} {c : Ω → ℝ} {q : Ω → J} {ψ : J → I → ℤ}
    {s : ℝ} (hs : 0 < s) (hn : ∀ x : F, LocalField.residueNormalizedAbsoluteValue F x = ‖x‖ ^ s)
    (hb : IwasawaBlocks Q D π P α c q ψ) :
    GradedWalls Q Φ a P (ordinaryHeight D π) α c q ψ s := by
  intro U hU V hV y hadj hsub
  let u : ↥(parabolics Φ a) := ⟨U,hU⟩
  let v : ↥(parabolics Φ a) := ⟨V,hV⟩
  obtain ⟨r,N,hq,hi,hk,hz,hν,hp,hl,hnm,n,L,κ,fk,f,wt,hy,hc,ha,he,hker,ρ,b,hb,hcont,hf⟩ :=
    hb u v y hadj hsub
  obtain ⟨χ,_,hχ⟩ := hb.2
  refine ⟨r,N,hq,hi,hk,?_,hν,hp,hl,hnm,n,L,κ,fk,f,wt,hy,hc,ha,?_,ρ,b,
    (rationalCharacterEval χ).comp φ.toMonoidHom,hcont,?_,?_,?_,?_,hf,(fun l =>
      (pos D π).1 s hs hn v wt ρ b hb l.val)⟩
  · intro l
    obtain ⟨p,hp,h1⟩ := hz l
    rw [← hp]
    simpa [h1] using Langlands.Endoscopy.Weighted.Unramified.ordinaryHeight_mul_compact D π u p 1 D.K.one_mem
  · intro x
    obtain ⟨hQ,m,hx⟩ := he x
    refine ⟨hQ,?_⟩
    intro T hT ht
    have e (W : ↥(parabolics Φ a)) (hw : V \ U ⊆ W.val) :
        ordinaryHeight D π (L.E x).val.val W.val = π (localHeight MD m).toAdd := by
      obtain ⟨p,k,hpk,hm⟩ := hx W hw
      rw [hpk,Langlands.Endoscopy.Weighted.Unramified.ordinaryHeight_mul_compact D π W p _ k.property,hm]
    exact (e v Finset.sdiff_subset).trans (e ⟨T,hT⟩ ht).symm
  · exact (continuous_rationalCharacterEval MD χ).comp φ.continuous
  · intro l
    rw [hi,hm]
    change ρ (D.incl (φ l)) b = (rationalCharacterEval χ (φ l) : F) • b
    simpa only [D.retract] using
      hχ ⟨_,D.mem v (φ l)⟩
  · intro eb
    simpa [eb] using hb.1 1 D.K.one_mem
  · intro l hl
    obtain ⟨p,hp,h1⟩ := hker l hl
    rw [← hp,hχ p,h1,map_one,Units.val_one,one_smul]

/-- The sup norm of a finite nonempty family of field elements is the norm of
one of its coordinates. -/
private lemma value_of_norm {κ : Type} [Fintype κ] [Nonempty κ] (v : κ → F) :
    ∃ z : F, ‖v‖ = ‖z‖ := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) Finset.univ_nonempty
  exact ⟨v k,le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun l => hk l (Finset.mem_univ l)) (norm_le_pi_norm v k)⟩

set_option maxHeartbeats 1200000 in
/-- `RaoLinesStatement` from the evaluation and positivity of ordinary heights,
the adjacent height ratios of graded walls and separating chamber paths. -/
theorem raoLines_of (pos : OrdinaryPositivityStatement.{t,e,u,v,w,z})
    (walls : GradedWallsStatement.{t,e,u,v,w,z}) (paths : ChamberPathStatement.{e}) :
    RaoLinesStatement.{t,e,u,v,w,z} := by
  intro F _ _ _ _ I _ S G _ _ _ _ _ _ _ _ X _ M _ _ _ _ _ _ _ _ Y _ B C A H δ MD _ E _ _ _ Φ a
    Q P R j D π φ P₀ Z hΦ ha hsep hk hm hn Ω J _ _ α χ c q ψ mult hα hneg hall hmul hpow hav hblocks hp
  have height := ((pos D π).2 hsep).2 Q.D.P P₀ hk (fun m => ⟨φ m,(hm m).symm⟩) hn
  have hwall := walls_of_blocks pos φ hm Z.positive Z.normalization hblocks
  have norm (T : ↥(parabolics Φ a)) (i : Z.J) (g : G) :
      Real.exp (-Z.weight T i (ordinaryHeight D π g T.val) / Z.s) = ‖Z.rep T i g⁻¹ (Z.v T i)‖ :=
    (pos D π).1 Z.s Z.positive Z.normalization T _ _ _ (Z.line T i) g
  have horder (T : ↥(parabolics Φ a)) (i : Z.J) (r : J) : ∃ k : ℕ, (k : ℝ) = Z.weight T i
      (∑ l with q l = r ∧ α l ∈ T.val, c l • restrictedRoot a (α l)) := by
    obtain ⟨L⟩ := paths E Φ a hΦ ha _ P₀.property _ T.property
    refine path_order (Q := Q) (h := ordinaryHeight D π) (ψ := ψ) (s := Z.s) L hneg ?_ r
    exact walls Q Φ a P₀.val (ordinaryHeight D π) height α c q ψ Z.s Z.positive hav hwall
      T.val T.property (Z.weight T i) (Z.dominant T i) fun l => by
        rw [norm]
        exact value_of_norm _
  refine ⟨horder,height,?_⟩
  intro W
  let L : W.LeviData Φ a := {
    Ω := Ω, α := α, roots := hα, χ := χ, c := c, allowed := hall
    G := fun _ _ _ _ _ => 0 }
  let T := ↥(parabolics Φ a)
  let e := Fintype.equivFin T
  let Λ := Fin (Fintype.card T) × Z.J
  let t (l : Λ) : ↥(parabolics Φ a) := e.symm l.1
  let idx (U : Finset E) (i : Z.J) : Λ := (e (if h : U ∈ parabolics Φ a then ⟨U,h⟩ else P₀), i)
  have he (U : Finset E) (h : U ∈ parabolics Φ a) (i : Z.J) : t (idx U i) = ⟨U,h⟩ := by
    simp [t,idx,h]
  have hidx (l : Λ) : l = idx (t l).val l.2 := by
    simp [idx, (t l).property,t]
  let V : OrbitChart.ExtremalData L := {
    Λ := Λ
    κ := Z.κ
    J := Z.J
    B := J
    s := Z.s
    positive := Z.positive
    normalization := Z.normalization
    weight := fun l => Z.weight (t l) l.2
    index := idx
    dual := fun U i => Z.dual (t (idx U i)) i
    recover := by
      intro U hU x
      simpa only [he U hU,show ∀ i, (idx U i).2 = i from fun _ => rfl] using
        Z.recover ⟨U,hU⟩ x
    rep := fun l => (Z.rep (t l) l.2).comp j
    v := fun l => Z.v (t l) l.2
    unit := by
      intro l
      simpa using (Z.line (t l) l.2).1 1 D.K.one_mem
    ψ := ψ
    q := q
    mult := mult
    pos := hmul
    power := hpow
    avoid := hav
    order := fun l r => (horder (t l) l.2 r).choose
    pairing := by
      intro U hU i r
      rw [he U hU i]
      exact (horder ⟨U,hU⟩ i r).choose_spec }
  refine ⟨L,V,hneg,(fun l => Z.algebraic (t l) l.2),?_,hp,hwall,?_⟩
  · intro n U hU i
    change ‖Z.rep (t (idx U i)) i (j n.val⁻¹) (Z.v (t (idx U i)) i)‖ ^ Z.s =
      Real.exp (-Z.weight (t (idx U i)) i (ordinaryHeight D π (j n.val) U))
    rw [he U hU i,map_inv,← norm,← Real.exp_mul,div_mul_cancel₀ _ Z.positive.ne']
  · intro l
    exact ⟨_,(t l).property,l.2,hidx l,Z.dominant (t l) l.2⟩

/-- Parabolic lines give integral orders, Iwasawa heights and Rao weights. -/
theorem raoLines : RaoLinesStatement.{t,e,u,v,w,z} :=
  raoLines_of ordinaryPositivity gradedWalls raoChambers.1

end Langlands.Endoscopy.Weighted.Unramified
