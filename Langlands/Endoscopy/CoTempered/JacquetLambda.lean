import Langlands.Endoscopy.CoTempered.JacquetChoiceA
import Langlands.Endoscopy.CoTempered.JacquetWeil
import Langlands.Endoscopy.CoTempered.BlockSplit
import Langlands.Endoscopy.CoTempered.InitialFamilyPresents
import Langlands.Endoscopy.CoTempered.InitialShapeSplit
import Langlands.Endoscopy.Parameter.BlockLambda
import Langlands.Endoscopy.Parameter.SimConjCancel

/-! # Cancelling the removed segments in the infinitesimal parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetLambda
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne JacquetBlocks JacquetSegments
open JacquetGamma

universe u g r i o w t v k a l

variable {W : Type w}

/-- The expansion of the block with label `(b, c, l)` into the `l` blocks of Deligne
length one of the restriction to the Artin norm diagonal. -/
def expand (t : W × ℤ × ℕ) : Multiset (W × ℤ × ℕ) :=
  (Finset.univ : Finset (Fin t.2.2)).val.map fun k : Fin t.2.2 =>
    (t.1, expandedExponent t.2.1 t.2.2 k, 1)

theorem expand_family {r : ℕ} (b : Fin r → W) (c : Fin r → ℤ) (d : Fin r → ℕ+) :
    (Finset.univ.val.map (fun i => (b i, c i, (d i : ℕ)))).bind expand =
      Finset.univ.val.map (fun k : Σ i, Fin (d i) =>
        (b k.1, expandedExponent (c k.1) (d k.1) k.2, (1 : ℕ))) := by
  rw [Multiset.bind_map]
  change _ = Multiset.map _ (Finset.univ.val.bind (fun i : Fin r =>
    (Finset.univ : Finset (Fin (d i))).val.map (Sigma.mk i)))
  rw [Multiset.map_bind]
  apply Multiset.bind_congr
  intro i _
  rw [Multiset.map_map]
  rfl

section Lambda
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The infinitesimal parameter as a family of matrices on the Weil group. -/
abbrev lam {N : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) N) (w : weilSubgroup F E) :
    Matrix (Fin N) (Fin N) ℂ :=
  (artinLambda F E φ w : ComplexGL N)

omit [Fact p.Prime] in
theorem simConj_of_units {X : Type*} {N : ℕ} {A B : X → ComplexGL N} (g : ComplexGL N)
    (h : ∀ x, g * A x = B x * g) :
    SimConj (fun x => (A x : Matrix (Fin N) (Fin N) ℂ)) (fun x => (B x : Matrix (Fin N) (Fin N) ℂ)) :=
  ⟨Equiv.refl _, g, fun x => by
    rw [Matrix.reindex_refl_refl]
    exact congrArg Units.val (h x)⟩

/-- Restrict a simultaneous conjugacy of the values to the Artin norm diagonal. -/
theorem lam_simConj {N : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) N) {n : Type*}
    [Fintype n] [DecidableEq n] {B : weilSubgroup F E × SL₂ → Matrix n n ℂ}
    (h : SimConj (fun x => (φ.val x : Matrix (Fin N) (Fin N) ℂ)) B) :
    SimConj (lam φ) (fun w => B (w, (artinNorm F E).diagonal w)) :=
  h.comp fun w => (w, (artinNorm F E).diagonal w)

/-- **Cancellation of removed blocks in the infinitesimal parameters.** Let `φ` be the
block sum of `φ'` and `R`, and let `χ` be presented by the blocks of `χ'` together with
the expansion of the blocks of `R` into blocks of Deligne length one. If the infinitesimal
parameters of `χ` and `φ` are conjugate, then so are those of `χ'` and `φ'`. -/
theorem lambda_cancel (cancel : SimConjCancelStatement.{u,0}) (hL : BlockLambdaStatement.{u})
    {N N' M : ℕ} {χ φ : LRep nonarchimedean (weilSubgroup F E) N}
    {χ' φ' : LRep nonarchimedean (weilSubgroup F E) N'}
    {R : LRep nonarchimedean (weilSubgroup F E) M}
    {m : W → ℕ} {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)}
    {Δ' ΔR : Multiset (W × ℤ × ℕ)}
    (orig : ∃ g : ComplexGL N, ∀ w, g * artinLambda F E χ w = artinLambda F E φ w * g)
    (sum : IsBlockSum φ φ' R)
    (hχ : InitialFamilyShape F E χ ρ (Δ' + ΔR.bind expand))
    (hχ' : InitialFamilyShape F E χ' ρ Δ')
    (hR : InitialFamilyShape F E R ρ ΔR) :
    ∃ g : ComplexGL N', ∀ w, g * artinLambda F E χ' w = artinLambda F E φ' w * g := by
  classical
  obtain ⟨N₁, h₁, hp₁⟩ := hχ'.exists_presents
  obtain ⟨NR, hRΔ, -⟩ := hR.exists_presents
  let N₂ : Multiset (W × ℤ × ℕ+) := NR.bind fun l =>
    (Finset.univ : Finset (Fin l.2.2)).val.map fun k : Fin l.2.2 =>
      (l.1, expandedExponent l.2.1 l.2.2 k, 1)
  have h₂ : N₂.map initialLabel = ΔR.bind expand := by
    rw [hRΔ, Multiset.map_bind, Multiset.bind_map]
    refine Multiset.bind_congr fun l _ => ?_
    rw [Multiset.map_map]
    rfl
  obtain ⟨N₀, h₀, hp₀⟩ := hχ.exists_presents
  have hN : N₀ = N₁ + N₂ := Multiset.map_injective initialLabel_injective
    (by rw [Multiset.map_add, ← h₀, ← h₁, h₂])
  rw [hN] at hp₀
  obtain ⟨n₁, n₂, χ₁, χ₂, hs, hq₁, hq₂⟩ :=
    Presents.exists_isBlockSum (k := nonarchimedean) (φ := χ) (B := shapeBlock F E ρ) hp₀
  have c₁ := hq₁.unique hp₁
  have hχ₂ : InitialFamilyShape F E χ₂ ρ (ΔR.bind expand) := by
    rw [← h₂]
    exact (initialFamilyShape_iff_presents χ₂ ρ N₂).mpr hq₂
  obtain ⟨r, b, c, d, e, g, hm, hg⟩ := hR
  obtain ⟨r', b', c', d', e', g', hm', hg'⟩ := hχ₂
  rw [hm, expand_family] at hm'
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq _ _ hm'.symm
  have hb : b' = fun k => b (σ k).1 :=
    funext fun k => (congrArg Prod.fst (hσ k)).symm
  have hc : c' = fun k => expandedExponent (c (σ k).1) (d (σ k).1) (σ k).2 :=
    funext fun k => (congrArg (fun x => x.2.1) (hσ k)).symm
  have hd : d' = fun _ => 1 :=
    funext fun k => Subtype.ext (congrArg (fun x => x.2.2) (hσ k)).symm
  subst b' c' d'
  have hM : n₂ = M := by
    let f : (Σ k : Fin r', Fin (m (b (σ k).1)) × Fin ((1 : ℕ+) : ℕ)) ≃
        Σ i, Fin (m (b i)) × Fin (d i) :=
      (Equiv.sigmaCongr (β₂ := fun a => Fin (m (b a.1))) σ
        (fun k => Equiv.prodUnique (Fin (m (b (σ k).1))) (Fin 1))).trans
        ((Equiv.sigmaAssoc (β := fun i => Fin (d i)) (fun i _ => Fin (m (b i)))).trans
          (Equiv.sigmaCongrRight fun i => (Equiv.sigmaEquivProd (Fin (d i)) (Fin (m (b i)))).trans
            (Equiv.prodComm _ _)))
    simpa using Fintype.card_congr (e'.symm.trans (f.trans e))
  subst hM
  obtain ⟨G, hG⟩ := hL F E R χ₂ (fun i => ρ (b i)) c d e g σ e' g' hg hg'
  obtain ⟨g₀, hg₀⟩ := orig
  have s1 : SimConj (lam χ) (lam φ) := simConj_of_units g₀ hg₀
  have s2 := lam_simConj χ ((isBlockSum_iff_simConj χ χ₁ χ₂).mp hs)
  have s3 := lam_simConj φ ((isBlockSum_iff_simConj φ φ' R).mp sum)
  have s4 := lam_simConj χ₁ c₁
  have s5 : SimConj (lam χ₂) (lam R) := (simConj_of_units G hG).symm
  have s6 := s4.fromBlocks s5
  have total := s6.symm.trans (s2.symm.trans (s1.trans s3))
  obtain ⟨P, hP⟩ := (cancel (lam χ') (lam φ') (lam R) total).exists_units
  exact ⟨P, fun w => Units.ext (hP w)⟩

end Lambda

section Strings

theorem univ_map_fin {α : Type*} (n : ℕ) (f : ℕ → α) :
    (Finset.univ : Finset (Fin n)).val.map (fun i : Fin n => f i) = (Multiset.range n).map f := by
  rw [Fin.univ_val_map, List.ofFn_eq_map, ← Multiset.coe_range, ← List.map_coe_finRange_eq_range,
    Multiset.map_coe, List.map_map]
  rfl

theorem strings_single (b : W) (n : ℕ) :
    initialStrings {(b, n)} =
      (Multiset.range n).map fun i : ℕ => (b, (n : ℤ) - 1 - 2 * (i : ℤ), 1) := by
  rw [initialStrings, Multiset.singleton_bind]
  exact univ_map_fin n fun i : ℕ => (b, (n : ℤ) - 1 - 2 * (i : ℤ), 1)

theorem expand_range (t : W × ℤ × ℕ) :
    expand t = (Multiset.range t.2.2).map fun k : ℕ => (t.1, expandedExponent t.2.1 t.2.2 k, 1) :=
  univ_map_fin t.2.2 fun k : ℕ => (t.1, expandedExponent t.2.1 t.2.2 k, 1)

/-- The strings of a block of length `d + 2 + 2s` are those of the block of length `d`
together with the expansions of the pair of twisted blocks of length `s + 1` with
exponents `±(d + 1 + s)`. -/
theorem strings_top (b : W) (d s n l : ℕ) (hn : n = d + 2 + 2 * s) (hl : l = s + 1) (c : ℤ)
    (hc : c = (d : ℤ) + 1 + s) :
    initialStrings {(b, n)} = initialStrings {(b, d)} + (twists b c l).bind expand := by
  subst hn hl hc
  rw [strings_single, strings_single, twists, Multiset.add_bind, Multiset.singleton_bind,
    Multiset.singleton_bind, expand_range, expand_range]
  have hsplit : d + 2 + 2 * s = (s + 1) + d + (s + 1) := by ring
  rw [hsplit, Multiset.range_add, Multiset.range_add, Multiset.map_add, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  have hA : (Multiset.range (s + 1)).map (fun i : ℕ =>
      (b, (((s + 1 + d + (s + 1) : ℕ)) : ℤ) - 1 - 2 * (i : ℤ), 1)) =
      (Multiset.range (s + 1)).map (fun k : ℕ =>
        (b, expandedExponent ((d : ℤ) + 1 + s) (s + 1) k, 1)) :=
    Multiset.map_congr rfl fun i _ => by
      simp only [expandedExponent, Prod.mk.injEq, true_and, and_true]; push_cast; ring
  have hB : (Multiset.range d).map ((fun i : ℕ =>
      (b, (((s + 1 + d + (s + 1) : ℕ)) : ℤ) - 1 - 2 * (i : ℤ), 1)) ∘ fun x => s + 1 + x) =
      (Multiset.range d).map (fun i : ℕ => (b, (d : ℤ) - 1 - 2 * (i : ℤ), 1)) :=
    Multiset.map_congr rfl fun i _ => by
      simp only [Function.comp, Prod.mk.injEq, true_and, and_true]; push_cast; ring
  have hC : (Multiset.range (s + 1)).map ((fun i : ℕ =>
      (b, (((s + 1 + d + (s + 1) : ℕ)) : ℤ) - 1 - 2 * (i : ℤ), 1)) ∘ fun x => s + 1 + d + x) =
      (Multiset.range (s + 1)).map (fun k : ℕ =>
        (b, expandedExponent (-((d : ℤ) + 1 + s)) (s + 1) k, 1)) :=
    Multiset.map_congr rfl fun i _ => by
      simp only [Function.comp, expandedExponent, Prod.mk.injEq, true_and, and_true]
      push_cast; ring
  rw [hA, hB, hC]
  abel

theorem strings_replicate (k : ℕ) (x : W × ℕ) :
    initialStrings (Multiset.replicate k x) = k • initialStrings {x} := by
  induction k with
  | zero => simp [initialStrings]
  | succ k ih =>
    rw [Multiset.replicate_succ, ← Multiset.singleton_add, initialStrings_add, ih, succ_nsmul,
      add_comm]

theorem bind_nsmul {α β : Type*} (k : ℕ) (X : Multiset α) (f : α → Multiset β) :
    (k • X).bind f = k • X.bind f := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Multiset.add_bind, ih, succ_nsmul]

/-- The strings of the removed blocks of case (a) are those of the added blocks together
with the expansions of the removed ordinary pairs. -/
theorem strings_removedA (ρ : W) (d s m : ℕ) :
    initialStrings (removedA ρ (d + 2) (d + 2 + 2 * s) (m + 1)) =
      initialStrings (added ρ (d + 2) (m + 1)) + (pairs ρ (d + 2) (m + 1) s).bind expand := by
  rw [initialStrings_added, removedA, pairs, Nat.add_sub_cancel, initialStrings_add,
    Multiset.add_bind, strings_replicate, strings_replicate, bind_nsmul,
    strings_top ρ d 0 (d + 2) 1 (by ring) rfl (((d + 2 : ℕ) : ℤ) - 1) (by push_cast; ring),
    strings_top ρ d s (d + 2 + 2 * s) (s + 1) rfl rfl (((d + 2 : ℕ) : ℤ) - 1 + s)
      (by push_cast; ring), nsmul_add, succ_nsmul]
  abel

variable [DecidableEq W]

/-- **The strings in case (a).** The strings of `φ` are those of the residual parameter
`residualA` together with the expansions of the ordinary pairs removed in case (a). -/
theorem strings_residualA {φ : Multiset (W × ℕ)} {ρ : W} {d t m : ℕ} (hd : 2 ≤ d) (hdt : d ≤ t)
    (hp : t % 2 = d % 2) (hm : 0 < m) (hr : removedA ρ d t m ≤ φ) :
    initialStrings φ =
      initialStrings (residualA φ ρ d t m) + (pairs ρ d m ((t - d) / 2)).bind expand := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = d' + 2 + 2 * s := ⟨(t - (d' + 2)) / 2, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hs : (d' + 2 + 2 * s - (d' + 2)) / 2 = s := by omega
  rw [hs, residualA, initialStrings_add, add_assoc, ← strings_removedA, ← initialStrings_add,
    tsub_add_cancel_of_le hr]

end Strings

section CaseA
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}

/-- **The smaller infinitesimal agreement in case (a).** For the smaller Arthur parameter
with the strings of `residualA` in the common basis and the ordinary parameter of a
recovered tempered source, the infinitesimal parameters agree. The removed ordinary
segments are split off the original ordinary parameter, and their expansion is cancelled
against the strings removed from the original Arthur parameter. -/
theorem infinitesimalA [DecidableEq W] (cancel : SimConjCancelStatement.{u,0})
    (hL : BlockLambdaStatement.{u}) (matchWeil : InitialWeilMatchStatement.{u,w})
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀} {δ : Λ}
    {y : Key K} {q : B.Presentation y} {A : JacquetRank c.T q} {cat : BlockTraceCatalog B}
    {o' : (B.packet q.residual).Occ} {Q : StarSource (A.inducing cat) S o'}
    (basis : JacquetBasisA c C δ)
    (parts : c.mark.hnt.m₀ = Q.m₀ + removed δ C.d C.m ((C.t - C.d) / 2))
    (same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ)
    (temp : SimConj (pieceValue ⟨_, c.mark.ordinary.φ⟩) (pieceValue ⟨_, Q.φ⟩))
    (arthur : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep A.ψ₀)
      basis.ρ (initialStrings (residualA c.X.φ₀ C.ρ C.d C.t C.m))) :
    Infinitesimal A.factors := by
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  obtain ⟨n, P, hsum, hshape⟩ :=
    basis.line.split matchWeil direct ordinary C.hd hm parts same temp
  have hr : removedA C.ρ C.d C.t C.m ≤ c.X.φ₀ := removedA_le rfl (C.mem _ C.dt le_rfl C.parity)
  have hχ := basis.arthur
  rw [strings_residualA C.hd C.dt C.parity hm hr] at hχ
  have h := lambda_cancel cancel hL basis.infinitesimal hsum hχ arthur hshape
  exact h

/-- **The smaller standard shape in case (a).** If the tempered piece of the original
ordinary parameter has the shape `Δt` in the basis `ρ`, and the ordinary segments retained
by the tempered source and their conjugate duals are conjugate to the blocks with labels
`lab` and `dlab`, then the smaller ordinary parameter has the shape `Δt` together with these
labels. -/
theorem standardA (direct : DirectSumLStatement.{u})
    (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {y : Key K} {q : B.Presentation y} {A : JacquetRank c.T q} {cat : BlockTraceCatalog B}
    {o' : (B.packet q.residual).Occ} {Q : StarSource (A.inducing cat) S o'}
    (sub : Q.m₀ ≤ c.mark.hnt.m₀)
    (same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ)
    (temp : SimConj (pieceValue ⟨_, c.mark.ordinary.φ⟩) (pieceValue ⟨_, Q.φ⟩))
    {m : W → ℕ} (ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (m b))
    {Δt : Multiset (W × ℤ × ℕ)}
    (tempShape : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E c.mark.ordinary.φ ρ Δt)
    (lab dlab : HalfSegment Λ → W × ℤ × ℕ+)
    (hlab : ∀ s ∈ Q.m₀, SimConj (pieceValue (JacquetOrdinary.piece c s))
      (shapeBlock c.X.D.factors.F c.X.D.factors.E ρ (lab s)))
    (hdlab : ∀ s ∈ Q.m₀, SimConj
      (pieceValue ⟨_, reflect c.X.D.factors.lift (JacquetOrdinary.piece c s).2⟩)
      (shapeBlock c.X.D.factors.F c.X.D.factors.E ρ (dlab s))) :
    InitialFamilyShape c.X.D.factors.F c.X.D.factors.E A.φπ₀ ρ
      (Δt + (Q.m₀.map lab + Q.m₀.map dlab).map initialLabel) := by
  obtain ⟨retain, -⟩ := ordinary direct c
  obtain ⟨x, hx, hφ⟩ := retain A Q sub same temp
  obtain ⟨Nt, hNt, hpt⟩ := tempShape.exists_presents
  have hφ' : Realizes c.mark.ordinary.φ (⟨_, c.mark.ordinary.φ⟩ ::ₘ
      paired c.X.D.factors.lift ((0 : HalfMultisegment Λ).map (JacquetOrdinary.piece c))) := by
    rw [Multiset.map_zero, paired_zero]
    exact (realizes_iff_presents _ _).mpr (Presents.single (κ := fun x : Piece _ _ => Fin x.1)
      (B := pieceValue) (⟨_, c.mark.ordinary.φ⟩ : Piece _ _))
  have h := Realizes.presents_add (JacquetOrdinary.piece c) lab dlab hlab hdlab hx.symm
    (zero_add Q.m₀).symm hφ hφ' hpt
  rw [hNt, ← Multiset.map_add]
  exact (initialFamilyShape_iff_presents _ ρ _).mpr h

end CaseA

end Langlands.Endoscopy.CoTempered.JacquetLambda
