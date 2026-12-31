import Langlands.Stabilization.Global.HeckeBlockMatrices
import Langlands.Stabilization.Global.HeckeParameterSlice

/-! # Proper tensor terms along two successive transfers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical NumberField
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.BaseChange.AuxiliaryTransfer

namespace Langlands.Stabilization.Global
open HeckeSpectrum HeckeBlockTransfer HeckeBlockMatrices HeckeBlockSources
universe u

namespace HeckeBlockComposite
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
  [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z X Y : HeckeStage F}
  {R : HeckeRanks F K A} {L M : HeckeLower R N} (P : HeckeParameter Z K A N)
  (S : HeckeTransfer Y.U Y.D X.U X.D) (T : HeckeTransfer X.U X.D Z.U Z.D)
  {V : Finset (FinitePlace F)} (a : Y.U.CAAt Y.D V)

/-- The two local correspondences share an intermediate Frobenius orbit.
There is no compatibility requirement between the choices at different places. -/
def Chain (D : Twist P L) (G : Twist P M) : Prop :=
  ∃ (b : Family L.G.Z L.c) (d : Family M.G.Z M.c),
    ∀ᶠ v in cofinite, ∀ hs : v ∉ S.bad, ∀ ht : v ∉ T.bad, ∀ ha : v ∉ V,
      ∃ y, (S.embedding v hs).Matches (a.val.value v ha) y ∧
      ∃ x : FrobeniusLift (Z.U.L v).toMatrixLGroup,
        (T.embedding v ht).Matches y (Quotient.mk _ x) ∧ ∀ w : FinitePlacesAbove K v,
        ∃ B C, At L.G.P b w B ∧ At M.G.P d w C ∧
          Upper (HeckeDualBlocks.standard P (fun h => ht (T.target h)) w x)
            ((D.z v w : ℂ) • B) ((G.z v w : ℂ) • C)

theorem intermediate (e : Family X (S.transfer.val (classOf a))) :
    ∀ᶠ v in cofinite, ∀ hs : v ∉ S.bad, ∀ ha : v ∉ V, ∀ he : v ∉ e.level, ∀ y,
      (S.embedding v hs).Matches (a.val.value v ha) y → y = e.a.val.value v he := by
  obtain ⟨U, W, d, b, hd, hb, hm⟩ := (S.transfer.property (classOf a) _).mp rfl
  have hd' : ∀ᶠ v in cofinite, ∀ hu : v ∉ U, ∀ ha : v ∉ V,
      d.value v hu = a.val.value v ha := Quotient.exact hd
  have hb' : ∀ᶠ v in cofinite, ∀ hw : v ∉ W, ∀ he : v ∉ e.level,
      b.value v hw = e.a.val.value v he :=
    Quotient.exact (hb.trans (congrArg Subtype.val e.eq.symm))
  unfold HeckeTransfer.Matches at hm
  filter_upwards [hd', hb', hm, U.finite_toSet.compl_mem_cofinite,
    W.finite_toSet.compl_mem_cofinite] with v ed eb h hu hw hs ha he y hy
  rw [← eb hw he]
  apply X.U.separates v (fun h => hs (S.target h))
  funext g
  rw [S.satake v hs _ _ hy g, S.satake v hs _ _ (h hs hu hw) g, ed hu ha]

variable {P S T a} {D : Twist P L} {G : Twist P M} {t : ℝ}

theorem Chain.product (h : Chain P S T a D G) (e : Family X (S.transfer.val (classOf a))) :
    Product P T e.a D G := by
  obtain ⟨b, d, h⟩ := h
  refine ⟨b, d, ?_⟩
  filter_upwards [h, intermediate S a e, S.bad.finite_toSet.compl_mem_cofinite,
    V.finite_toSet.compl_mem_cofinite] with v hv he hs ha ht hu
  obtain ⟨y, hy, x, hx, hw⟩ := hv hs ht ha
  rw [he hs ha hu y hy] at hx
  exact ⟨x, hx, hw⟩

theorem Chain.pair (h : Chain P S T a D G)
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (HeckeDualBlocks.Chart P hv))
    (hd : L.n + M.n = N) (hl : HeckeBlockRadius.Compatible P L)
    (hm : HeckeBlockRadius.Compatible P M) (ht : t ^ 2 = L.t ^ 2 + M.t ^ 2) :
    Pair P t ((T.transfer.val ∘ S.transfer.val) (classOf a)) L M := by
  obtain ⟨e⟩ := Family.exists_rep (Z := X) (S.transfer.val (classOf a))
  have hp := (h.product e).pair hc hd hl hm ht
  rw [e.eq] at hp
  exact hp

/-- Tensor tests indexed first by the source class, then by the
individual lower pairs contributing to that class. -/
structure Rows (R : HeckeRanks F K A) (N : ℕ) (Y : HeckeStage F)
    (σ : HeckeData.Symmetries F Y.G) where
  I : Y.U.CA Y.D → Type
  L : ∀ d, I d → HeckeLower R N
  M : ∀ d, I d → HeckeLower R N
  p : ∀ d i, Y.D.symmetric σ →ₗ[ℂ]
    TensorProduct ℂ (L d i).SymmetricTests (M d i).SymmetricTests

namespace Rows
variable {σ : HeckeData.Symmetries F Y.G} (H : Rows R N Y σ)
  (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D) (W : Y.U.ClassParts Y.D) (B : Set (Y.D.symmetric σ))

def value (f : Y.D.symmetric σ) (d : Y.U.CA Y.D) (i : H.I d) : ℂ :=
  (H.L d i).pairing (H.M d i) (H.p d i f)

/-- An identity for each separate source class on a spanning set. -/
def Expands : Prop :=
  Submodule.span ℂ B = ⊤ ∧ ∀ f ∈ B, ∀ d, HasSum (H.value f d) (W ⟨f.val, f.property.1⟩ d)

/-- Summability before cancellation inside each source class. -/
def Absolute : Prop :=
  ∀ f ∈ B, ∀ c, Summable fun j : Σ d : {d // q d = c}, H.I d.val =>
    H.value f j.1.val j.2

variable {H W B q}

theorem Expands.absolute (he : H.Expands W B)
    (hf : ∀ f ∈ B, ∃ U : Finset (Y.U.CA Y.D), ∀ d ∉ U, ∀ i, H.value f d i = 0) :
    H.Absolute q B := by
  intro f h c
  obtain ⟨U, hu⟩ := hf f h
  have hs : Summable (fun d => ∑' i, ‖H.value f d i‖) := by
    refine summable_of_ne_finset_zero (s := U) fun d hd => ?_
    simp [hu d hd]
  apply Summable.of_norm
  exact (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    ⟨fun d => (he.2 f h d.val).summable.norm, hs.subtype {d | q d = c}⟩

theorem fibre (c : Z.U.CA Z.D) (f : Y.D.space) :
    HasSum (fun d : {d // q d = c} => W f d.val) (Y.component q W c f) := by
  apply (hasSum_subtype_iff_indicator (s := {d | q d = c}) (f := W f)).mpr
  exact (HeckeParameterSlice.fibre q (W f) c).congr_fun fun d => by simp [Set.indicator_apply]

theorem Expands.products (he : H.Expands W B)
    (hp : ∀ d i, Pair P t (q d) (H.L d i) (H.M d i)) (ha : H.Absolute q B) :
    Products P R t (Y := Y) σ q W := by
  intro c
  refine ⟨Σ d : {d // q d = c}, H.I d.val, fun j => H.L j.1.val j.2,
    fun j => H.M j.1.val j.2, fun j => H.p j.1.val j.2,
    fun j => by
      have h := hp j.1.val j.2
      rw [j.1.property] at h
      exact h, B, he.1, ?_⟩
  intro f hf
  exact (fibre (q := q) (W := W) c ⟨f.val, f.property.1⟩).sigma_of_hasSum
    (fun d => he.2 f hf d.val) (ha f hf c)

/-- A nonzero grouped value needs just one contributing tensor on
one spanning test. This step does not interchange infinite sums. -/
theorem Expands.source (he : H.Expands W B)
    (hp : ∀ d i, Pair P t (q d) (H.L d i) (H.M d i))
    (ho : HeckeBlockRadius.Opposite P) (ht : 0 ≤ t) {c : Z.U.CA Z.D}
    (f : Y.D.space) (hf : f.val ∈ Y.D.symmetric σ) (hn : Y.component q W c f ≠ 0) :
    P.ProductSource R t c := by
  by_contra hx
  let inc := Submodule.inclusion (show Y.D.symmetric σ ≤ Y.D.space from fun _ h => h.1)
  let A := (Y.component q W c).comp inc
  have hz : B ⊆ LinearMap.ker A := by
    intro g hg
    apply LinearMap.mem_ker.mpr
    apply (fibre (q := q) (W := W) c (inc g)).unique
    have hzero (d : {d // q d = c}) : W (inc g) d.val = 0 := by
      apply (he.2 g hg d.val).unique
      have hval (i : H.I d.val) : H.value g d.val i = 0 := by
        by_contra hn'
        obtain ⟨hl, hm⟩ := HeckeLower.stable_of_pairing (H.L d.val i) (H.M d.val i) hn'
        have hpair := hp d.val i
        rw [d.property] at hpair
        exact hx ⟨_, _, hpair.1, hl, hm, fun s hs r hr => hpair.reads ho ht hs hr⟩
      rw [show H.value g d.val = fun _ => 0 from funext hval]
      exact hasSum_zero
    simp only [hzero]
    exact hasSum_zero
  have hs := Submodule.span_le.mpr hz
  rw [he.1] at hs
  exact hn (LinearMap.mem_ker.mp (hs (Submodule.mem_top (x := (⟨f.val, hf⟩ : Y.D.symmetric σ)))))

variable (H P S T t)

/-- The degree and size identities and the matching standard blocks
for every tensor in the source expansion. -/
def Matching : Prop :=
  ∀ d i, let L := H.L d i
    let M := H.M d i
    L.n + M.n = N ∧ HeckeBlockRadius.Compatible P L ∧ HeckeBlockRadius.Compatible P M ∧
      t ^ 2 = L.t ^ 2 + M.t ^ 2 ∧
      ∃ (a : Family Y d) (D : Twist P L) (G : Twist P M), Chain P S T a.a D G

variable {H P S T t}

theorem Matching.pairs (hm : H.Matching P S T t)
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (HeckeDualBlocks.Chart P hv)) :
    ∀ d i, Pair P t ((T.transfer.val ∘ S.transfer.val) d) (H.L d i) (H.M d i) := by
  intro d i
  obtain ⟨hd, hl, hr, ht, a, D, G, ha⟩ := hm d i
  have hp := ha.pair hc hd hl hr ht
  rw [a.eq] at hp
  exact hp

end Rows
end HeckeBlockComposite
open HeckeBlockComposite

/-- Classwise detection of lower sources and regrouping of the actual
tensor contributions below a simple datum. -/
def HeckeBlockCompositeStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z X Y : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A) (S : HeckeTransfer Y.U Y.D X.U X.D)
    (T : HeckeTransfer X.U X.D Z.U Z.D) (t : ℝ) (σ : HeckeData.Symmetries F Y.G)
    (W : Y.U.ClassParts Y.D) (H : Rows R N Y σ) (B : Set (Y.D.symmetric σ)),
    (∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (HeckeDualBlocks.Chart P hv)) →
    HeckeBlockRadius.Opposite P → 0 ≤ t → H.Expands W B → H.Matching P S T t →
    let q := T.transfer.val ∘ S.transfer.val
    (∀ c (f : Y.D.space), f.val ∈ Y.D.symmetric σ → Y.component q W c f ≠ 0 →
      P.ProductSource R t c) ∧
    (R.Below N → P.Separates → ∀ c, ¬ P.Occurs t c → ∀ f : Y.D.space,
      f.val ∈ Y.D.symmetric σ → Y.component q W c f = 0) ∧
    (H.Absolute q B → P.Factors R t (Y := Y) σ q W) ∧
    ((∀ f ∈ B, ∃ U : Finset (Y.U.CA Y.D), ∀ d ∉ U, ∀ i, H.value f d i = 0) →
      H.Absolute q B)

end Langlands.Stabilization.Global
