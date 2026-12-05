import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CoverMoves

/-!
# The left and right operators on Matsumoto's set commute

This file proves the analogue of the commutation calculation of Matsumoto's §7 (printed
p. 46, with the inputs of his Lemma 7.2 on printed p. 45) in the following scope: a finite
reduced root datum whose simple coroots span the cocharacter lattice (`hspan`), integral
Chevalley data `D` over a field `K`, and a torus cover `T` (`TorusCover`) with coefficients in
a commutative group `A`. For all simple roots `α` and `β`, the operator `λ_α` (covering left
multiplication by `n_α = w_α(1)`) commutes with `ρ_β` (covering right multiplication by
`n_β = w_β(1)`), and the operators
`λ(u)`, `ρ(u)` for `u ∈ U` commute with the Weyl operators on the other side. Matsumoto
compares his `λ_α` and `ρ_β⁻¹`, which cover translations by `w_α(-1)` and `w_β(-1)`, in the
types `A₁`, `A₂` and `C₂`, and reaches arbitrary rank through his Lemmas 6.8–6.11 (printed
pp. 41–43); here the calculation is done directly in every rank, within the scope above.

The proof first reduces to points whose underlying element is `x_α(a) π(t, σ) x_β(b)`, using that
`λ_α` and `ρ_β` intertwine the left and right translations by the subgroups `U'_α` and `U'_β`.
At such a point the four moves are computed from the Bruhat decompositions of
`n_α x_α(a) n x_β(b)` and `x_α(a) n x_β(b) n_β`, in the three cases `σ β ≠ ±α`, `σ β = α` and
`σ β = -α`, and the resulting coordinates agree by the identities of the torus cover.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u v w

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  {D : ChevalleyData P b} {K : Type u} [Field K] {A : Type v} [CommGroup A] [Finite J]
  [P.IsReduced] {T : TorusCover.{u, v, w} b K A} (hspan : P.corootSpan ℤ = ⊤)

/-! ### Bruhat decompositions at the decomposed points -/

section Decompositions

variable (D K)

omit [Finite J] in
/-- After a left Weyl move, the right coordinate is unchanged. -/
theorem decomp_left_weyl {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) (α β : b.support)
    (a c : K) (h1 : (weylPart D K n : Equiv.Perm J) β ≠ α)
    (ha : a = 0 ∨ b.IsPos ((weylPart D K n : Equiv.Perm J)⁻¹ α)) :
    ∃ v₁ ∈ D.posMinusSub K β,
      D.wn α * (D.x α a * n * D.x β c) = 1 * (D.wn α * n) * D.x β c * v₁ := by
  rcases ha with rfl | hpos
  · exact ⟨1, (D.posMinusSub K β).one_mem, by rw [ChevalleyData.x_zero]; group⟩
  · obtain ⟨c', -, hc'⟩ := weylSub_inv_conj_x D K hn α
    have hγ : (((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) α ∈ ChevalleyData.posMinus (b := b) β := by
      refine ⟨by simpa using hpos, fun e => h1 ?_⟩
      rw [← e]; simp
    refine ⟨D.x β (-c) * D.x _ (c' * a) * (D.x β (-c))⁻¹,
      D.x_conj_mem_posMinusSub (RootPairing.Base.isPos_of_mem_support β.2) hγ _ _, ?_⟩
    have e : D.x α a * n =
        n * D.x ((((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) α) (c' * a) := by
      rw [← hc']; group
    rw [show D.wn α * (D.x α a * n * D.x β c) = D.wn α * (D.x α a * n) * D.x β c by group, e,
      ChevalleyData.x_neg]
    group

/-- After a left torus move, the right coordinate is unchanged. -/
theorem decomp_left_torus {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) (α β : b.support)
    (a : Kˣ) (c : K) (h2 : (weylPart D K n : Equiv.Perm J) β ≠ P.reflectionPerm α α)
    (ha : ¬ b.IsPos ((weylPart D K n : Equiv.Perm J)⁻¹ α)) :
    ∃ v₁ ∈ D.posMinusSub K β,
      D.wn α * (D.x α (a : K) * n * D.x β c) =
        D.x α (-((a⁻¹ : Kˣ) : K)) *
          (D.torusHom (ChevalleyData.corootChar (P := P) (α : J) (-a⁻¹)) * n) *
          D.x β c * v₁ := by
  obtain ⟨c', -, hc'⟩ := weylSub_inv_conj_x D K hn (P.reflectionPerm α α)
  have hγ : (((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) (P.reflectionPerm α α) ∈
      ChevalleyData.posMinus (b := b) β := by
    refine ⟨?_, fun e => h2 ?_⟩
    · rw [weylPerm_opp, isPos_reflectionPerm_self_iff]; simpa using ha
    · rw [← e]; simp
  refine ⟨D.x β (-c) * D.x _ (c' * ((a⁻¹ : Kˣ) : K)) * (D.x β (-c))⁻¹,
    D.x_conj_mem_posMinusSub (RootPairing.Base.isPos_of_mem_support β.2) hγ _ _, ?_⟩
  have e : D.x (P.reflectionPerm α α) ((a⁻¹ : Kˣ) : K) * n =
      n * D.x ((((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) (P.reflectionPerm α α))
        (c' * ((a⁻¹ : Kˣ) : K)) := by
    rw [← hc']; group
  calc D.wn α * (D.x α (a : K) * n * D.x β c) = D.wn α * D.x α (a : K) * n * D.x β c := by group
    _ = D.x α (-((a⁻¹ : Kˣ) : K)) *
          D.torusHom (ChevalleyData.corootChar (P := P) (α : J) (-a⁻¹)) *
          (D.x (P.reflectionPerm α α) ((a⁻¹ : Kˣ) : K) * n) * D.x β c := by
        rw [wn_mul_x]; group
    _ = _ := by rw [e, D.x_neg (β : J) c]; group

omit [Finite J] in
/-- After a right Weyl move, the left coordinate is unchanged. -/
theorem decomp_right_weyl {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) (α β : b.support)
    (a c : K) (h1 : (weylPart D K n : Equiv.Perm J) β ≠ α)
    (hc : c = 0 ∨ b.IsPos ((weylPart D K n : Equiv.Perm J) β)) :
    ∃ u₁ ∈ D.posMinusSub K α,
      D.x α a * n * D.x β c * D.wn β = u₁ * (D.x α a * (n * D.wn β) * 1) := by
  rcases hc with rfl | hpos
  · exact ⟨1, (D.posMinusSub K α).one_mem, by rw [ChevalleyData.x_zero]; group⟩
  · obtain ⟨c', -, hc'⟩ := weylSub_conj_x D K hn β
    have hδ : (weylPart D K n : Equiv.Perm J) β ∈ ChevalleyData.posMinus (b := b) α := ⟨hpos, h1⟩
    refine ⟨D.x α a * D.x _ (c' * c) * (D.x α a)⁻¹,
      D.x_conj_mem_posMinusSub (RootPairing.Base.isPos_of_mem_support α.2) hδ _ _, ?_⟩
    have e : n * D.x β c = D.x ((weylPart D K n : Equiv.Perm J) β) (c' * c) * n := by
      rw [← hc']; group
    rw [mul_assoc (D.x α a), e]
    group

/-- After a right torus move, the left coordinate is unchanged. -/
theorem decomp_right_torus {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) (α β : b.support)
    (a : K) (c : Kˣ) (h2 : (weylPart D K n : Equiv.Perm J) β ≠ P.reflectionPerm α α)
    (hc : ¬ b.IsPos ((weylPart D K n : Equiv.Perm J) β)) :
    ∃ u₁ ∈ D.posMinusSub K α,
      D.x α a * n * D.x β (c : K) * D.wn β =
        u₁ * (D.x α a * (n * D.torusHom (ChevalleyData.corootChar (P := P) (β : J) (-c))) *
          D.x β (-((c⁻¹ : Kˣ) : K))) := by
  obtain ⟨c', -, hc'⟩ := weylSub_conj_x D K hn (P.reflectionPerm β β)
  have hδ : (weylPart D K n : Equiv.Perm J) (P.reflectionPerm β β) ∈ ChevalleyData.posMinus (b := b) α := by
    refine ⟨?_, fun e => h2 ?_⟩
    · rw [weylPerm_opp, isPos_reflectionPerm_self_iff]; exact hc
    · rw [weylPerm_opp] at e; rw [← e, opp_opp]
  refine ⟨D.x α a * D.x _ (c' * ((c⁻¹ : Kˣ) : K)) * (D.x α a)⁻¹,
    D.x_conj_mem_posMinusSub (RootPairing.Base.isPos_of_mem_support α.2) hδ _ _, ?_⟩
  have e : n * D.x (P.reflectionPerm β β) ((c⁻¹ : Kˣ) : K) =
      D.x ((weylPart D K n : Equiv.Perm J) (P.reflectionPerm β β)) (c' * ((c⁻¹ : Kˣ) : K)) * n := by
    rw [← hc']; group
  calc D.x α a * n * D.x β (c : K) * D.wn β = D.x α a * n * (D.x β (c : K) * D.wn β) := by group
    _ = D.x α a * (n * D.x (P.reflectionPerm β β) ((c⁻¹ : Kˣ) : K)) *
          D.torusHom (ChevalleyData.corootChar (P := P) (β : J) (-c)) *
          D.x β (-((c⁻¹ : Kˣ) : K)) := by rw [x_mul_wn]; group
    _ = _ := by rw [e]; group

omit [Finite J] [P.IsReduced] in
theorem rootValue_opp {K : Type u} [Field K] (α : J) (χ : Multiplicative X →* Kˣ) :
    rootValue P (P.reflectionPerm α α) χ = (rootValue P α χ)⁻¹ := by
  simp only [rootValue, root_reflectionPerm, reflection_apply_self, ofAdd_neg, map_inv]

variable {D K} in
include hspan in
/-- Conjugating `x_α` by `π(t, σ)` when `σ β = α`. -/
theorem piX_inv_conj_x_of_eq (x : T.H × weylPerms b) {α β : b.support}
    (h : (x.2 : Equiv.Perm J) β = α) (v : K) :
    (piX D T x)⁻¹ * D.x α v * piX D T x =
      D.x β ((rootValue P (α : J) (T.proj x.1))⁻¹ * v) := by
  have ht := D.torusHom_conj_x (T.proj x.1)⁻¹ α v
  have hinv : D.torusHom (T.proj x.1)⁻¹ = (D.torusHom (T.proj x.1))⁻¹ := map_inv D.torusHom _
  rw [hinv, inv_inv] at ht
  obtain ⟨hn1, -⟩ := nsec_conj_of_eq D K hspan x.2 h ((rootValue P (α : J) (T.proj x.1))⁻¹ * v)
  calc (piX D T x)⁻¹ * D.x α v * piX D T x =
      (nsec D K x.2)⁻¹ * ((D.torusHom (T.proj x.1))⁻¹ * D.x α v * D.torusHom (T.proj x.1)) *
        nsec D K x.2 := by rw [piX]; group
    _ = (nsec D K x.2)⁻¹ * D.x α ((rootValue P (α : J) (T.proj x.1))⁻¹ * v) * nsec D K x.2 := by
        rw [ht]; rfl
    _ = _ := by rw [← hn1]; group

variable {D K} in
include hspan in
theorem piX_conj_x_of_eq (x : T.H × weylPerms b) {α β : b.support}
    (h : (x.2 : Equiv.Perm J) β = α) (v : K) :
    piX D T x * D.x β v * (piX D T x)⁻¹ =
      D.x α (rootValue P (α : J) (T.proj x.1) * v) := by
  obtain ⟨hn1, -⟩ := nsec_conj_of_eq D K hspan x.2 h v
  calc piX D T x * D.x β v * (piX D T x)⁻¹ = D.torusHom (T.proj x.1) *
      (nsec D K x.2 * D.x β v * (nsec D K x.2)⁻¹) * (D.torusHom (T.proj x.1))⁻¹ := by
        rw [piX]; group
    _ = _ := by rw [hn1, D.torusHom_conj_x]; rfl

variable {D K} in
include hspan in
theorem piX_conj_x_opp_of_eq_opp (x : T.H × weylPerms b) {α β : b.support}
    (h : (x.2 : Equiv.Perm J) β = P.reflectionPerm α α) (v : K) :
    piX D T x * D.x (P.reflectionPerm β β) v * (piX D T x)⁻¹ =
      D.x α (-(rootValue P (α : J) (T.proj x.1) * v)) := by
  obtain ⟨-, hn2⟩ := nsec_conj_of_eq_opp D K hspan x.2 h v
  calc piX D T x * D.x (P.reflectionPerm β β) v * (piX D T x)⁻¹ = D.torusHom (T.proj x.1) *
      (nsec D K x.2 * D.x (P.reflectionPerm β β) v * (nsec D K x.2)⁻¹) *
        (D.torusHom (T.proj x.1))⁻¹ := by rw [piX]; group
    _ = _ := by
        rw [hn2, D.torusHom_conj_x]; congr 1
        change ((rootValue P (α : J) (T.proj x.1) : Kˣ) : K) * -v = _
        ring

variable {D K} in
include hspan in
theorem piX_inv_conj_x_opp_of_eq_opp (x : T.H × weylPerms b) {α β : b.support}
    (h : (x.2 : Equiv.Perm J) β = P.reflectionPerm α α) (v : K) :
    (piX D T x)⁻¹ * D.x (P.reflectionPerm α α) v * piX D T x =
      D.x β (-(rootValue P (α : J) (T.proj x.1) * v)) := by
  have ht := D.torusHom_conj_x (T.proj x.1)⁻¹ (P.reflectionPerm α α) v
  have hinv : D.torusHom (T.proj x.1)⁻¹ = (D.torusHom (T.proj x.1))⁻¹ := map_inv D.torusHom _
  rw [hinv, inv_inv] at ht
  obtain ⟨hn1, -⟩ := nsec_conj_of_eq_opp D K hspan x.2 h
    (-(rootValue P (α : J) (T.proj x.1) * v))
  rw [neg_neg] at hn1
  calc (piX D T x)⁻¹ * D.x (P.reflectionPerm α α) v * piX D T x =
      (nsec D K x.2)⁻¹ * ((D.torusHom (T.proj x.1))⁻¹ * D.x (P.reflectionPerm α α) v *
        D.torusHom (T.proj x.1)) * nsec D K x.2 := by rw [piX]; group
    _ = (nsec D K x.2)⁻¹ * D.x (P.reflectionPerm α α)
        (rootValue P (α : J) (T.proj x.1) * v) * nsec D K x.2 := by
        rw [ht]; congr 3
        change ((rootValue P (P.reflectionPerm α α) (T.proj x.1)⁻¹ : Kˣ) : K) * v = _
        rw [rootValue_inv, rootValue_opp, inv_inv]
    _ = _ := by rw [← hn1]; group

variable {D K} in
include hspan in
/-- After a left torus move when `σ β = -α`. -/
theorem decompC_left_torus (x : T.H × weylPerms b) {α β : b.support}
    (h : (x.2 : Equiv.Perm J) β = P.reflectionPerm α α) (a : Kˣ) (c : K) :
    D.wn α * (D.x α (a : K) * piX D T x * D.x β c) =
      D.x α (-((a⁻¹ : Kˣ) : K)) *
        (D.torusHom (ChevalleyData.corootChar (P := P) (α : J) (-a⁻¹)) * piX D T x) *
        D.x β (-(rootValue P (α : J) (T.proj x.1) * ((a⁻¹ : Kˣ) : K)) + c) * 1 := by
  have h2 := piX_inv_conj_x_opp_of_eq_opp (D := D) hspan x h ((a⁻¹ : Kˣ) : K)
  calc D.wn α * (D.x α (a : K) * piX D T x * D.x β c) =
      D.wn α * D.x α (a : K) * piX D T x * D.x β c := by group
    _ = D.x α (-((a⁻¹ : Kˣ) : K)) *
        D.torusHom (ChevalleyData.corootChar (P := P) (α : J) (-a⁻¹)) *
        (piX D T x * ((piX D T x)⁻¹ * D.x (P.reflectionPerm α α) ((a⁻¹ : Kˣ) : K) *
          piX D T x)) * D.x β c := by rw [wn_mul_x]; group
    _ = _ := by rw [h2, ChevalleyData.x_add]; group

variable {D K} in
include hspan in
/-- After a right torus move when `σ β = -α`. -/
theorem decompC_right_torus (x : T.H × weylPerms b) {α β : b.support}
    (h : (x.2 : Equiv.Perm J) β = P.reflectionPerm α α) (a : K) (c : Kˣ) :
    D.x α a * piX D T x * D.x β (c : K) * D.wn β =
      1 * (D.x α (a + -(rootValue P (α : J) (T.proj x.1) * ((c⁻¹ : Kˣ) : K))) *
        (piX D T x * D.torusHom (ChevalleyData.corootChar (P := P) (β : J) (-c))) *
        D.x β (-((c⁻¹ : Kˣ) : K))) := by
  have h1 := piX_conj_x_opp_of_eq_opp (D := D) hspan x h ((c⁻¹ : Kˣ) : K)
  calc D.x α a * piX D T x * D.x β (c : K) * D.wn β =
      D.x α a * piX D T x * (D.x β (c : K) * D.wn β) := by group
    _ = D.x α a * (piX D T x * D.x (P.reflectionPerm β β) ((c⁻¹ : Kˣ) : K) * (piX D T x)⁻¹) *
        (piX D T x * D.torusHom (ChevalleyData.corootChar (P := P) (β : J) (-c))) *
        D.x β (-((c⁻¹ : Kˣ) : K)) := by rw [x_mul_wn]; group
    _ = _ := by rw [h1, ← ChevalleyData.x_add]; group

end Decompositions

namespace Sset

/-! ### Evaluating the Weyl operators at decomposed points -/

omit [Finite J] [P.IsReduced] in
theorem chev_mem_of_rep {u n v : GL (Fin D.n) K} (hu : u ∈ D.chevSub K)
    (hn : n ∈ D.weylSub K) (hv : v ∈ D.chevSub K) : u * n * v ∈ D.chevSub K :=
  (D.chevSub K).mul_mem ((D.chevSub K).mul_mem hu (D.weylSub_le_chevSub hn)) hv

theorem coe_inv_weylPart_piX (x : T.H × weylPerms b) :
    ((((weylPart D K (piX D T x))⁻¹ : weylPerms b)) : Equiv.Perm J) =
      (x.2 : Equiv.Perm J)⁻¹ := by
  rw [weylPart_piX]; rfl

theorem lamWFun_snd_of_weyl_rep (α : b.support) (q : Sset D T) {u₁ v : GL (Fin D.n) K}
    (hu₁ : u₁ ∈ D.posMinusSub K α) (hv : v ∈ D.posSub K) {a : K}
    (hg : q.1.1 = u₁ * (D.x α a * piX D T q.1.2 * v))
    (ha : a = 0 ∨ b.IsPos ((q.1.2.2 : Equiv.Perm J)⁻¹ α)) :
    (lamWFun T hspan α q).1.2 = lamX T α q.1.2 := by
  have hn := piX_mem_weylSub D T q.1.2
  have hw : bruhatN D K (D.wn α * q.1.1) = D.wn α * bruhatN D K q.1.1 := by
    rw [q.2.2, hg, bruhatN_wn_mul_posMinus D K α hu₁
      (chev_mem_of_rep (x_mem_chevSub D K _ _) hn (posSub_le_chevSub D K hv)),
      bruhatN_wn_mul_of_weyl D K α hn hv (by rwa [coe_inv_weylPart_piX])]
  rw [lamWFun_of_weyl hspan α q hw]

theorem lamWFun_snd_of_torus_rep (α : b.support) (q : Sset D T) {u₁ v : GL (Fin D.n) K}
    (hu₁ : u₁ ∈ D.posMinusSub K α) (hv : v ∈ D.posSub K) (a : Kˣ)
    (hg : q.1.1 = u₁ * (D.x α (a : K) * piX D T q.1.2 * v))
    (ha : ¬ b.IsPos ((q.1.2.2 : Equiv.Perm J)⁻¹ α)) :
    (lamWFun T hspan α q).1.2 = (T.lift α (-a⁻¹) * q.1.2.1, q.1.2.2) := by
  have hn := piX_mem_weylSub D T q.1.2
  have hs : bruhatN D K (D.wn α * q.1.1) =
      D.torusHom (ChevalleyData.corootChar (P := P) (α : J) (-a⁻¹)) * bruhatN D K q.1.1 := by
    rw [q.2.2, hg, bruhatN_wn_mul_posMinus D K α hu₁
      (chev_mem_of_rep (x_mem_chevSub D K _ _) hn (posSub_le_chevSub D K hv)),
      bruhatN_wn_mul_of_torus D K α hn hv a (by rwa [coe_inv_weylPart_piX])]
  rw [lamWFun_of_torus hspan α q _ hs]

theorem rhoWFun_snd_of_weyl_rep (β : b.support) (q : Sset D T) {u v₁ : GL (Fin D.n) K}
    (hu : u ∈ D.posSub K) (hv₁ : v₁ ∈ D.posMinusSub K β) {c : K}
    (hg : q.1.1 = u * piX D T q.1.2 * D.x β c * v₁)
    (hc : c = 0 ∨ b.IsPos ((q.1.2.2 : Equiv.Perm J) β)) :
    (rhoWFun T hspan β q).1.2 = rhoX T β q.1.2 := by
  have hn := piX_mem_weylSub D T q.1.2
  have hw : bruhatN D K (q.1.1 * D.wn β) = bruhatN D K q.1.1 * D.wn β := by
    rw [q.2.2, hg, bruhatN_mul_posMinus_wn D K β hv₁
      ((D.chevSub K).mul_mem ((D.chevSub K).mul_mem (posSub_le_chevSub D K hu)
        (D.weylSub_le_chevSub hn)) (x_mem_chevSub D K _ _)),
      bruhatN_mul_wn_of_weyl D K β hn hu (by rwa [weylPart_piX])]
  rw [rhoWFun_of_weyl hspan β q hw]

theorem rhoWFun_snd_of_torus_rep (β : b.support) (q : Sset D T) {u v₁ : GL (Fin D.n) K}
    (hu : u ∈ D.posSub K) (hv₁ : v₁ ∈ D.posMinusSub K β) (c : Kˣ)
    (hg : q.1.1 = u * piX D T q.1.2 * D.x β (c : K) * v₁)
    (hc : ¬ b.IsPos ((q.1.2.2 : Equiv.Perm J) β)) :
    (rhoWFun T hspan β q).1.2 =
      (q.1.2.1 * T.theta q.1.2.2 (T.lift β (-c)), q.1.2.2) := by
  have hn := piX_mem_weylSub D T q.1.2
  have hs : bruhatN D K (q.1.1 * D.wn β) =
      bruhatN D K q.1.1 * D.torusHom (ChevalleyData.corootChar (P := P) (β : J) (-c)) := by
    rw [q.2.2, hg, bruhatN_mul_posMinus_wn D K β hv₁
      ((D.chevSub K).mul_mem ((D.chevSub K).mul_mem (posSub_le_chevSub D K hu)
        (D.weylSub_le_chevSub hn)) (x_mem_chevSub D K _ _)),
      bruhatN_mul_wn_of_torus D K β hn hu c (by rwa [weylPart_piX])]
  rw [rhoWFun_of_torus hspan β q _ hs]

/-! ### Intertwining with the unipotent translations -/

theorem wn_conj_mem_posSub (α : b.support) {u : GL (Fin D.n) K} (hu : u ∈ D.posMinusSub K α) :
    D.wn α * u * (D.wn α)⁻¹ ∈ D.posSub K :=
  D.posMinusSub_le_posSub α (D.wn_conj_mem_posMinusSub α hu)

theorem wn_inv_conj_mem_posSub (β : b.support) {v : GL (Fin D.n) K}
    (hv : v ∈ D.posMinusSub K β) : (D.wn β)⁻¹ * v * D.wn β ∈ D.posSub K :=
  D.posMinusSub_le_posSub β (wn_inv_conj_mem_posMinusSub D K β hv)

theorem lamWFun_lamUFun (α : b.support) {u : GL (Fin D.n) K} (hu : u ∈ D.posMinusSub K α)
    (q : Sset D T) :
    lamWFun T hspan α (lamUFun T (D.posMinusSub_le_posSub α hu) q) =
      lamUFun T (wn_conj_mem_posSub α hu) (lamWFun T hspan α q) := by
  have hu' := D.posMinusSub_le_posSub α hu
  have e1 : bruhatN D K (D.wn α * (u * q.1.1)) = bruhatN D K (D.wn α * q.1.1) :=
    bruhatN_wn_mul_posMinus D K α hu q.2.1
  have e2 : bruhatN D K (u * q.1.1) = bruhatN D K q.1.1 := bruhatN_pos_mul D K hu' q.2.1
  apply Subtype.ext
  rcases bruhatN_wn_mul_cases D K α q.2.1 with hw | ⟨s, hs⟩
  · have hw' : bruhatN D K (D.wn α * (u * q.1.1)) = D.wn α * bruhatN D K (u * q.1.1) := by
      rw [e1, e2, hw]
    rw [lamWFun_of_weyl hspan α (lamUFun T hu' q) hw']
    change _ = (D.wn α * u * (D.wn α)⁻¹ * (lamWFun T hspan α q).1.1,
      (lamWFun T hspan α q).1.2)
    rw [lamWFun_of_weyl hspan α q hw]
    exact Prod.ext (by change D.wn α * (u * q.1.1) = _; group) rfl
  · have hs' : bruhatN D K (D.wn α * (u * q.1.1)) =
        D.torusHom (ChevalleyData.corootChar (P := P) (α : J) s) *
          bruhatN D K (u * q.1.1) := by
      rw [e1, e2, hs]
    rw [lamWFun_of_torus hspan α (lamUFun T hu' q) s hs']
    change _ = (D.wn α * u * (D.wn α)⁻¹ * (lamWFun T hspan α q).1.1,
      (lamWFun T hspan α q).1.2)
    rw [lamWFun_of_torus hspan α q s hs]
    exact Prod.ext (by change D.wn α * (u * q.1.1) = _; group) rfl

theorem rhoWFun_lamUFun (β : b.support) {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K)
    (q : Sset D T) :
    rhoWFun T hspan β (lamUFun T hu q) = lamUFun T hu (rhoWFun T hspan β q) := by
  have e1 : bruhatN D K (u * q.1.1 * D.wn β) = bruhatN D K (q.1.1 * D.wn β) := by
    rw [mul_assoc]; exact bruhatN_pos_mul D K hu (mul_wn_mem β q)
  have e2 : bruhatN D K (u * q.1.1) = bruhatN D K q.1.1 := bruhatN_pos_mul D K hu q.2.1
  apply Subtype.ext
  rcases bruhatN_mul_wn_cases D K β q.2.1 with hw | ⟨s, hs⟩
  · have hw' : bruhatN D K (u * q.1.1 * D.wn β) = bruhatN D K (u * q.1.1) * D.wn β := by
      rw [e1, e2, hw]
    rw [rhoWFun_of_weyl hspan β (lamUFun T hu q) hw']
    change _ = (u * (rhoWFun T hspan β q).1.1, (rhoWFun T hspan β q).1.2)
    rw [rhoWFun_of_weyl hspan β q hw]
    exact Prod.ext (mul_assoc _ _ _) rfl
  · have hs' : bruhatN D K (u * q.1.1 * D.wn β) = bruhatN D K (u * q.1.1) *
        D.torusHom (ChevalleyData.corootChar (P := P) (β : J) s) := by
      rw [e1, e2, hs]
    rw [rhoWFun_of_torus hspan β (lamUFun T hu q) s hs']
    change _ = (u * (rhoWFun T hspan β q).1.1, (rhoWFun T hspan β q).1.2)
    rw [rhoWFun_of_torus hspan β q s hs]
    exact Prod.ext (mul_assoc _ _ _) rfl

theorem rhoWFun_rhoUFun (β : b.support) {v : GL (Fin D.n) K} (hv : v ∈ D.posMinusSub K β)
    (q : Sset D T) :
    rhoWFun T hspan β (rhoUFun T (D.posMinusSub_le_posSub β hv) q) =
      rhoUFun T (wn_inv_conj_mem_posSub β hv) (rhoWFun T hspan β q) := by
  have hv' := D.posMinusSub_le_posSub β hv
  have e1 : bruhatN D K (q.1.1 * v * D.wn β) = bruhatN D K (q.1.1 * D.wn β) :=
    bruhatN_mul_posMinus_wn D K β hv q.2.1
  have e2 : bruhatN D K (q.1.1 * v) = bruhatN D K q.1.1 := bruhatN_mul_pos D K hv' q.2.1
  apply Subtype.ext
  rcases bruhatN_mul_wn_cases D K β q.2.1 with hw | ⟨s, hs⟩
  · have hw' : bruhatN D K (q.1.1 * v * D.wn β) = bruhatN D K (q.1.1 * v) * D.wn β := by
      rw [e1, e2, hw]
    rw [rhoWFun_of_weyl hspan β (rhoUFun T hv' q) hw']
    change _ = ((rhoWFun T hspan β q).1.1 * ((D.wn β)⁻¹ * v * D.wn β),
      (rhoWFun T hspan β q).1.2)
    rw [rhoWFun_of_weyl hspan β q hw]
    exact Prod.ext (by change q.1.1 * v * D.wn β = _; group) rfl
  · have hs' : bruhatN D K (q.1.1 * v * D.wn β) = bruhatN D K (q.1.1 * v) *
        D.torusHom (ChevalleyData.corootChar (P := P) (β : J) s) := by
      rw [e1, e2, hs]
    rw [rhoWFun_of_torus hspan β (rhoUFun T hv' q) s hs']
    change _ = ((rhoWFun T hspan β q).1.1 * ((D.wn β)⁻¹ * v * D.wn β),
      (rhoWFun T hspan β q).1.2)
    rw [rhoWFun_of_torus hspan β q s hs]
    exact Prod.ext (by change q.1.1 * v * D.wn β = _; group) rfl

theorem lamWFun_rhoUFun (α : b.support) {v : GL (Fin D.n) K} (hv : v ∈ D.posSub K)
    (q : Sset D T) :
    lamWFun T hspan α (rhoUFun T hv q) = rhoUFun T hv (lamWFun T hspan α q) := by
  have e1 : bruhatN D K (D.wn α * (q.1.1 * v)) = bruhatN D K (D.wn α * q.1.1) := by
    rw [← mul_assoc]; exact bruhatN_mul_pos D K hv (wn_mul_mem α q)
  have e2 : bruhatN D K (q.1.1 * v) = bruhatN D K q.1.1 := bruhatN_mul_pos D K hv q.2.1
  apply Subtype.ext
  rcases bruhatN_wn_mul_cases D K α q.2.1 with hw | ⟨s, hs⟩
  · have hw' : bruhatN D K (D.wn α * (q.1.1 * v)) = D.wn α * bruhatN D K (q.1.1 * v) := by
      rw [e1, e2, hw]
    rw [lamWFun_of_weyl hspan α (rhoUFun T hv q) hw']
    change _ = ((lamWFun T hspan α q).1.1 * v, (lamWFun T hspan α q).1.2)
    rw [lamWFun_of_weyl hspan α q hw]
    exact Prod.ext (mul_assoc _ _ _).symm rfl
  · have hs' : bruhatN D K (D.wn α * (q.1.1 * v)) =
        D.torusHom (ChevalleyData.corootChar (P := P) (α : J) s) *
          bruhatN D K (q.1.1 * v) := by
      rw [e1, e2, hs]
    rw [lamWFun_of_torus hspan α (rhoUFun T hv q) s hs']
    change _ = ((lamWFun T hspan α q).1.1 * v, (lamWFun T hspan α q).1.2)
    rw [lamWFun_of_torus hspan α q s hs]
    exact Prod.ext (mul_assoc _ _ _).symm rfl

/-! ### Reduction to decomposed points -/

variable (T) in
/-- The commutation of `λ_α` and `ρ_β` at a point. -/
def CommAt (α β : b.support) (q : Sset D T) : Prop :=
  lamWFun T hspan α (rhoWFun T hspan β q) = rhoWFun T hspan β (lamWFun T hspan α q)

theorem commAt_lamUFun (α β : b.support) {u : GL (Fin D.n) K} (hu : u ∈ D.posMinusSub K α)
    {q : Sset D T} (h : CommAt T hspan α β q) :
    CommAt T hspan α β (lamUFun T (D.posMinusSub_le_posSub α hu) q) := by
  unfold CommAt at h ⊢
  rw [rhoWFun_lamUFun hspan β _ q, lamWFun_lamUFun hspan α hu, h, lamWFun_lamUFun hspan α hu,
    rhoWFun_lamUFun hspan β]

theorem commAt_rhoUFun (α β : b.support) {v : GL (Fin D.n) K} (hv : v ∈ D.posMinusSub K β)
    {q : Sset D T} (h : CommAt T hspan α β q) :
    CommAt T hspan α β (rhoUFun T (D.posMinusSub_le_posSub β hv) q) := by
  unfold CommAt at h ⊢
  rw [rhoWFun_rhoUFun hspan β hv, lamWFun_rhoUFun hspan α _ _, h, lamWFun_rhoUFun hspan α,
    rhoWFun_rhoUFun hspan β hv]

/-- It suffices to prove the commutation at the points `x_α(a) π(x) x_β(c)`. -/
theorem commAt_of_rep (α β : b.support)
    (hrep : ∀ (q : Sset D T) (a c : K), q.1.1 = D.x α a * piX D T q.1.2 * D.x β c →
      CommAt T hspan α β q) (q : Sset D T) : CommAt T hspan α β q := by
  obtain ⟨hn, u, hu, v, hv, he⟩ := bruhatN_spec D K q.2.1
  rw [q.2.2] at he
  obtain ⟨u₁, hu₁, a, rfl⟩ :=
    D.exists_posMinus_mul_x (RootPairing.Base.isPos_of_mem_support α.2) hu
  obtain ⟨v₁, hv₁, c, hvc⟩ :=
    D.exists_posMinus_mul_x (RootPairing.Base.isPos_of_mem_support β.2) ((D.posSub K).inv_mem hv)
  have hv_eq : v = D.x β (-c) * v₁⁻¹ := by
    rw [ChevalleyData.x_neg, ← _root_.mul_inv_rev, ← hvc, inv_inv]
  let q₀ : Sset D T := ⟨(D.x α a * piX D T q.1.2 * D.x β (-c), q.1.2),
    chev_mem_of_rep (x_mem_chevSub D K _ _) (piX_mem_weylSub D T _) (x_mem_chevSub D K _ _),
    bruhatN_eq D K (x_mem_posSub D K (RootPairing.Base.isPos_of_mem_support α.2) a)
      (piX_mem_weylSub D T _) (x_mem_posSub D K (RootPairing.Base.isPos_of_mem_support β.2) _)
      rfl⟩
  have hq : q = lamUFun T (D.posMinusSub_le_posSub α hu₁)
      (rhoUFun T (D.posMinusSub_le_posSub β ((D.posMinusSub K β).inv_mem hv₁)) q₀) := by
    apply Subtype.ext
    change q.1 = (u₁ * (D.x α a * piX D T q.1.2 * D.x β (-c) * v₁⁻¹), q.1.2)
    rw [Prod.ext_iff]
    refine ⟨?_, rfl⟩
    rw [he, hv_eq]
    group
  rw [hq]
  exact commAt_lamUFun hspan α β hu₁
    (commAt_rhoUFun hspan α β ((D.posMinusSub K β).inv_mem hv₁) (hrep q₀ a (-c) rfl))

/-! ### The case `σ β ≠ ±α` -/

theorem lamX_snd (α : b.support) (x : T.H × weylPerms b) : (lamX T α x).2 = wsimple b α * x.2 := by
  unfold lamX; split_ifs <;> rfl

theorem rhoX_snd (β : b.support) (x : T.H × weylPerms b) : (rhoX T β x).2 = x.2 * wsimple b β := by
  unfold rhoX; split_ifs <;> rfl

theorem commAt_of_snd (α β : b.support) (q : Sset D T)
    (h : (lamWFun T hspan α (rhoWFun T hspan β q)).1.2 =
      (rhoWFun T hspan β (lamWFun T hspan α q)).1.2) :
    CommAt T hspan α β q := by
  apply Subtype.ext
  refine Prod.ext ?_ h
  change base (lamWFun T hspan α (rhoWFun T hspan β q)) =
    base (rhoWFun T hspan β (lamWFun T hspan α q))
  rw [base_lamWFun, base_rhoWFun, base_rhoWFun, base_lamWFun, mul_assoc]

theorem base_rhoWFun' (β : b.support) (q : Sset D T) :
    (rhoWFun T hspan β q).1.1 = q.1.1 * D.wn β := base_rhoWFun hspan β q

theorem base_lamWFun' (α : b.support) (q : Sset D T) :
    (lamWFun T hspan α q).1.1 = D.wn α * q.1.1 := base_lamWFun hspan α q

theorem commAt_caseA (α β : b.support) (q : Sset D T) (a c : K)
    (hq : q.1.1 = D.x α a * piX D T q.1.2 * D.x β c)
    (h1 : (q.1.2.2 : Equiv.Perm J) β ≠ α)
    (h2 : (q.1.2.2 : Equiv.Perm J) β ≠ P.reflectionPerm α α) :
    CommAt T hspan α β q := by
  have hn := piX_mem_weylSub D T q.1.2
  have hwp := weylPart_piX D T q.1.2
  have hαpos := RootPairing.Base.isPos_of_mem_support α.2
  have hβpos := RootPairing.Base.isPos_of_mem_support β.2
  have e1 : (q.1.2.2 : Equiv.Perm J)⁻¹ α ≠ β := by
    intro e; apply h1; rw [← e]; simp
  have e2 : (q.1.2.2 : Equiv.Perm J)⁻¹ α ≠ P.reflectionPerm β β := by
    intro e; apply h2
    have h3 : (q.1.2.2 : Equiv.Perm J) (P.reflectionPerm β β) = α := by rw [← e]; simp
    rw [weylPerm_opp] at h3
    rw [← h3, opp_opp]
  have hLL : b.IsPos (((q.1.2.2 * wsimple b β : weylPerms b) : Equiv.Perm J)⁻¹ α) ↔
      b.IsPos ((q.1.2.2 : Equiv.Perm J)⁻¹ α) := by
    rw [coe_inv_mul_wsimple]; exact isPos_simplePerm_iff e1 e2
  have hRR : b.IsPos (((wsimple b α * q.1.2.2 : weylPerms b) : Equiv.Perm J) β) ↔
      b.IsPos ((q.1.2.2 : Equiv.Perm J) β) := by
    rw [coe_wsimple_mul]; exact isPos_simplePerm_iff h1 h2
  have h1' : (weylPart D K (piX D T q.1.2) : Equiv.Perm J) β ≠ α := by rwa [hwp]
  have h2' : (weylPart D K (piX D T q.1.2) : Equiv.Perm J) β ≠ P.reflectionPerm α α := by
    rwa [hwp]
  apply commAt_of_snd
  by_cases hLW : a = 0 ∨ b.IsPos ((q.1.2.2 : Equiv.Perm J)⁻¹ α) <;>
    by_cases hRW : c = 0 ∨ b.IsPos ((q.1.2.2 : Equiv.Perm J) β)
  · -- two Weyl moves
    have hL1 := lamWFun_snd_of_weyl_rep hspan α q (D.posMinusSub K α).one_mem
      (x_mem_posSub D K hβpos c) (by rw [hq, one_mul]) hLW
    have hR1 := rhoWFun_snd_of_weyl_rep hspan β q (x_mem_posSub D K hαpos a)
      (D.posMinusSub K β).one_mem (by rw [hq, mul_one]) hRW
    obtain ⟨u₁, hu₁, hd⟩ := decomp_right_weyl D K hn α β a c h1' (by rwa [hwp])
    obtain ⟨v₁, hv₁, hd'⟩ := decomp_left_weyl D K hn α β a c h1' (by rwa [hwp])
    have hL2 := lamWFun_snd_of_weyl_rep hspan α (rhoWFun T hspan β q) hu₁ (D.posSub K).one_mem
      (by rw [base_rhoWFun', hR1, piX_rhoX D T hspan, hq, hd]) (by
        rw [hR1, rhoX_snd]; exact hLW.imp id hLL.2)
    have hR2 := rhoWFun_snd_of_weyl_rep hspan β (lamWFun T hspan α q) (D.posSub K).one_mem hv₁
      (by rw [base_lamWFun', hL1, piX_lamX D T hspan, hq, hd']) (by
        rw [hL1, lamX_snd]; exact hRW.imp id hRR.2)
    rw [hL2, hR2, hR1, hL1, lamX_rhoX]
  · -- left Weyl move, right torus move
    push Not at hRW
    obtain ⟨hc0, hcneg⟩ := hRW
    have hL1 := lamWFun_snd_of_weyl_rep hspan α q (D.posMinusSub K α).one_mem
      (x_mem_posSub D K hβpos c) (by rw [hq, one_mul]) hLW
    have hR1 := rhoWFun_snd_of_torus_rep hspan β q (x_mem_posSub D K hαpos a)
      (D.posMinusSub K β).one_mem (Units.mk0 c hc0) (by rw [hq, mul_one]; rfl) hcneg
    obtain ⟨u₁, hu₁, hd⟩ := decomp_right_torus D K hn α β a (Units.mk0 c hc0) h2' (by rwa [hwp])
    obtain ⟨v₁, hv₁, hd'⟩ := decomp_left_weyl D K hn α β a c h1' (by rwa [hwp])
    have hL2 := lamWFun_snd_of_weyl_rep hspan α (rhoWFun T hspan β q) hu₁
      (x_mem_posSub D K hβpos _)
      (by rw [base_rhoWFun', hR1, piX_mul_theta_lift, hq]; exact hd) (by rw [hR1]; exact hLW)
    have hR2 := rhoWFun_snd_of_torus_rep hspan β (lamWFun T hspan α q) (D.posSub K).one_mem hv₁
      (Units.mk0 c hc0) (by rw [base_lamWFun', hL1, piX_lamX D T hspan, hq, hd']; rfl)
      (by rw [hL1, lamX_snd]; exact mt hRR.1 hcneg)
    rw [hL2, hR2, hR1, hL1]
    exact lamX_mul_theta T α q.1.2 _
  · -- left torus move, right Weyl move
    push Not at hLW
    obtain ⟨ha0, haneg⟩ := hLW
    have hL1 := lamWFun_snd_of_torus_rep hspan α q (D.posMinusSub K α).one_mem
      (x_mem_posSub D K hβpos c) (Units.mk0 a ha0) (by rw [hq, one_mul]; rfl) haneg
    have hR1 := rhoWFun_snd_of_weyl_rep hspan β q (x_mem_posSub D K hαpos a)
      (D.posMinusSub K β).one_mem (by rw [hq, mul_one]) hRW
    obtain ⟨u₁, hu₁, hd⟩ := decomp_right_weyl D K hn α β a c h1' (by rwa [hwp])
    obtain ⟨v₁, hv₁, hd'⟩ := decomp_left_torus D K hn α β (Units.mk0 a ha0) c h2' (by rwa [hwp])
    have hL2 := lamWFun_snd_of_torus_rep hspan α (rhoWFun T hspan β q) hu₁ (D.posSub K).one_mem
      (Units.mk0 a ha0) (by rw [base_rhoWFun', hR1, piX_rhoX D T hspan, hq, hd]; rfl)
      (by rw [hR1, rhoX_snd]; exact mt hLL.1 haneg)
    have hR2 := rhoWFun_snd_of_weyl_rep hspan β (lamWFun T hspan α q)
      (x_mem_posSub D K hαpos _) hv₁
      (by rw [base_lamWFun', hL1, piX_lift_mul, hq]; exact hd') (by rw [hL1]; exact hRW)
    rw [hL2, hR2, hR1, hL1]
    exact (rhoX_mul_left T β _ q.1.2).symm
  · -- two torus moves
    push Not at hLW hRW
    obtain ⟨ha0, haneg⟩ := hLW
    obtain ⟨hc0, hcneg⟩ := hRW
    have hL1 := lamWFun_snd_of_torus_rep hspan α q (D.posMinusSub K α).one_mem
      (x_mem_posSub D K hβpos c) (Units.mk0 a ha0) (by rw [hq, one_mul]; rfl) haneg
    have hR1 := rhoWFun_snd_of_torus_rep hspan β q (x_mem_posSub D K hαpos a)
      (D.posMinusSub K β).one_mem (Units.mk0 c hc0) (by rw [hq, mul_one]; rfl) hcneg
    obtain ⟨u₁, hu₁, hd⟩ := decomp_right_torus D K hn α β a (Units.mk0 c hc0) h2' (by rwa [hwp])
    obtain ⟨v₁, hv₁, hd'⟩ := decomp_left_torus D K hn α β (Units.mk0 a ha0) c h2' (by rwa [hwp])
    have hL2 := lamWFun_snd_of_torus_rep hspan α (rhoWFun T hspan β q) hu₁
      (x_mem_posSub D K hβpos _) (Units.mk0 a ha0)
      (by rw [base_rhoWFun', hR1, piX_mul_theta_lift, hq]; exact hd) (by rw [hR1]; exact haneg)
    have hR2 := rhoWFun_snd_of_torus_rep hspan β (lamWFun T hspan α q)
      (x_mem_posSub D K hαpos _) hv₁ (Units.mk0 c hc0)
      (by rw [base_lamWFun', hL1, piX_lift_mul, hq]; exact hd') (by rw [hL1]; exact hcneg)
    rw [hL2, hR2, hR1, hL1]
    simp only [mul_assoc]

/-! ### The case `σ β = α` -/

theorem lamX_of_isPos (α : b.support) (x : T.H × weylPerms b)
    (h : b.IsPos ((x.2 : Equiv.Perm J)⁻¹ α)) : lamX T α x = (T.refl α x.1, wsimple b α * x.2) := by
  unfold lamX; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem lamX_of_not_isPos (α : b.support) (x : T.H × weylPerms b)
    (h : ¬ b.IsPos ((x.2 : Equiv.Perm J)⁻¹ α)) :
    lamX T α x = (T.refl α x.1 * T.tl α, wsimple b α * x.2) := by
  unfold lamX; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem rhoX_of_isPos (β : b.support) (x : T.H × weylPerms b)
    (h : b.IsPos ((x.2 : Equiv.Perm J) β)) : rhoX T β x = (x.1, x.2 * wsimple b β) := by
  unfold rhoX; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem rhoX_of_not_isPos (β : b.support) (x : T.H × weylPerms b)
    (h : ¬ b.IsPos ((x.2 : Equiv.Perm J) β)) :
    rhoX T β x = (x.1 * T.theta (x.2 * wsimple b β) (T.tl β), x.2 * wsimple b β) := by
  unfold rhoX; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem commAt_caseB (α β : b.support) (q : Sset D T) (a c : K)
    (hq : q.1.1 = D.x α a * piX D T q.1.2 * D.x β c)
    (hB : (q.1.2.2 : Equiv.Perm J) β = α) :
    CommAt T hspan α β q := by
  have := ChevalleyData.isTorsionFree_weight P
  set m := rootValue P (α : J) (T.proj q.1.2.1) with hm
  have hαpos := RootPairing.Base.isPos_of_mem_support α.2
  have hβpos := RootPairing.Base.isPos_of_mem_support β.2
  have e : (q.1.2.2 : Equiv.Perm J)⁻¹ α = β := by rw [← hB]; simp
  have hL : b.IsPos ((q.1.2.2 : Equiv.Perm J)⁻¹ α) := e ▸ hβpos
  have hR : b.IsPos ((q.1.2.2 : Equiv.Perm J) β) := hB ▸ hαpos
  have hL' : ¬ b.IsPos (((q.1.2.2 * wsimple b β : weylPerms b) : Equiv.Perm J)⁻¹ α) := by
    rw [coe_inv_mul_wsimple, e]; exact not_isPos_simplePerm_self b β
  have hR' : ¬ b.IsPos (((wsimple b α * q.1.2.2 : weylPerms b) : Equiv.Perm J) β) := by
    rw [coe_wsimple_mul, hB]; exact not_isPos_simplePerm_self b α
  have hL1 := lamWFun_snd_of_weyl_rep hspan α q (D.posMinusSub K α).one_mem
    (x_mem_posSub D K hβpos c) (by rw [hq, one_mul]) (Or.inr hL)
  have hR1 := rhoWFun_snd_of_weyl_rep hspan β q (x_mem_posSub D K hαpos a)
    (D.posMinusSub K β).one_mem (by rw [hq, mul_one]) (Or.inr hR)
  -- the decompositions after one move
  have hdL : (lamWFun T hspan α q).1.1 =
      1 * piX D T (lamWFun T hspan α q).1.2 * D.x β ((m⁻¹ : Kˣ) * a + c) * 1 := by
    rw [base_lamWFun', hL1, piX_lamX D T hspan, hq, ChevalleyData.x_add]
    have h1 := piX_inv_conj_x_of_eq (D := D) hspan q.1.2 hB a
    calc D.wn α * (D.x α a * piX D T q.1.2 * D.x β c) =
        D.wn α * piX D T q.1.2 * ((piX D T q.1.2)⁻¹ * D.x α a * piX D T q.1.2) * D.x β c := by
          group
      _ = _ := by rw [h1]; simp only [one_mul, mul_one, mul_assoc]; rfl
  have hdR : (rhoWFun T hspan β q).1.1 =
      1 * (D.x α (a + m * c) * piX D T (rhoWFun T hspan β q).1.2 * 1) := by
    rw [base_rhoWFun', hR1, piX_rhoX D T hspan, hq, ChevalleyData.x_add]
    have h2 := piX_conj_x_of_eq (D := D) hspan q.1.2 hB c
    calc D.x α a * piX D T q.1.2 * D.x β c * D.wn β =
        D.x α a * (piX D T q.1.2 * D.x β c * (piX D T q.1.2)⁻¹) * piX D T q.1.2 * D.wn β := by
          group
      _ = _ := by rw [h2]; simp only [one_mul, mul_one, mul_assoc]; rfl
  have hσL : (lamWFun T hspan α q).1.2.2 = wsimple b α * q.1.2.2 := by rw [hL1, lamX_snd]
  have hσR : (rhoWFun T hspan β q).1.2.2 = q.1.2.2 * wsimple b β := by rw [hR1, rhoX_snd]
  apply commAt_of_snd
  by_cases hb : ((m⁻¹ : Kˣ) : K) * a + c = 0
  · have ha : a + m * c = 0 := by
      have : a + m * c = m * (((m⁻¹ : Kˣ) : K) * a + c) := by
        rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul]
      rw [this, hb, mul_zero]
    have hL2 := lamWFun_snd_of_weyl_rep hspan α (rhoWFun T hspan β q)
      (D.posMinusSub K α).one_mem (D.posSub K).one_mem hdR (Or.inl ha)
    have hR2 := rhoWFun_snd_of_weyl_rep hspan β (lamWFun T hspan α q)
      (D.posSub K).one_mem (D.posMinusSub K β).one_mem hdL (Or.inl hb)
    rw [hL2, hR2, hR1, hL1, lamX_rhoX]
  · have ha : a + m * c ≠ 0 := by
      have : a + m * c = m * (((m⁻¹ : Kˣ) : K) * a + c) := by
        rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul]
      rw [this]; exact mul_ne_zero m.ne_zero hb
    have hL2 := lamWFun_snd_of_torus_rep hspan α (rhoWFun T hspan β q)
      (D.posMinusSub K α).one_mem (D.posSub K).one_mem (Units.mk0 _ ha) hdR (by rw [hσR]; exact hL')
    have hR2 := rhoWFun_snd_of_torus_rep hspan β (lamWFun T hspan α q)
      (D.posSub K).one_mem (D.posMinusSub K β).one_mem (Units.mk0 _ hb) hdL (by rw [hσL]; exact hR')
    rw [hL2, hR2, hR1, hL1, rhoX_of_isPos β _ hR, lamX_of_isPos α _ hL]
    refine Prod.ext ?_ (wsimple_conj q.1.2.2 hB)
    simp only
    rw [T.theta_simple_mul _ α hL, MulAut.mul_apply, T.theta_lift q.1.2.2 hB, T.refl_lift_self,
      T.refl_apply, ← hm, mul_assoc, T.mul_lift, ← hm, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
      one_mul]
    congr 2
    apply Units.ext
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mul]
    have hm0 : (m : K) ≠ 0 := m.ne_zero
    have hb' : (m : K)⁻¹ * a + c ≠ 0 := by rwa [Units.val_inv_eq_inv_val] at hb
    have e : -((m : K)⁻¹ * a + c) = -(a + m * c) * (m : K)⁻¹ := by field_simp
    rw [e, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hm0, mul_one, inv_neg]

/-! ### The case `σ β = -α` -/

/-- The facts about `σ` used in the case `σ β = -α`. -/
structure CaseCData (α β : b.support) (σ : weylPerms b) : Prop where
  hL : ¬ b.IsPos ((σ : Equiv.Perm J)⁻¹ α)
  hR : ¬ b.IsPos ((σ : Equiv.Perm J) β)
  hL' : b.IsPos (((σ * wsimple b β : weylPerms b) : Equiv.Perm J)⁻¹ α)
  hR' : b.IsPos (((wsimple b α * σ : weylPerms b) : Equiv.Perm J) β)
  hτ : ((σ * wsimple b β : weylPerms b) : Equiv.Perm J) β = α
  hW1 : σ * wsimple b β = wsimple b α * σ

omit [Finite J] [P.IsReduced] in
theorem wsimple_mul_mul_wsimple {α β : b.support} {σ : weylPerms b}
    (h : σ * wsimple b β = wsimple b α * σ) : wsimple b α * (σ * wsimple b β) = σ := by
  rw [h, ← mul_assoc, wsimple_mul_self, one_mul]

theorem caseCData_of (α β : b.support) (σ : weylPerms b)
    (hC : (σ : Equiv.Perm J) β = P.reflectionPerm α α) : CaseCData α β σ := by
  have hαpos := RootPairing.Base.isPos_of_mem_support α.2
  have hβpos := RootPairing.Base.isPos_of_mem_support β.2
  have e : (σ : Equiv.Perm J)⁻¹ α = P.reflectionPerm β β := by
    rw [Equiv.Perm.inv_eq_iff_eq, weylPerm_opp, hC, opp_opp]
  refine ⟨?_, ?_, ?_, ?_, ?_, wsimple_conj_opp σ hC⟩
  · rw [e, isPos_reflectionPerm_self_iff, not_not]; exact hβpos
  · rw [hC, isPos_reflectionPerm_self_iff, not_not]; exact hαpos
  · rw [coe_inv_mul_wsimple, e]; simp only [simplePerm, reflectionPerm_self]; exact hβpos
  · rw [coe_wsimple_mul, hC]; simp only [simplePerm, reflectionPerm_self]; exact hαpos
  · change (σ : Equiv.Perm J) (simplePerm b β β) = α
    simp only [simplePerm]
    rw [weylPerm_opp, hC, opp_opp]

theorem commAt_caseC_zero_zero (α β : b.support) (q : Sset D T)
    (hq : q.1.1 = D.x α 0 * piX D T q.1.2 * D.x β 0)
    (hC : (q.1.2.2 : Equiv.Perm J) β = P.reflectionPerm α α) :
    CommAt T hspan α β q := by
  have hαpos := RootPairing.Base.isPos_of_mem_support α.2
  have hβpos := RootPairing.Base.isPos_of_mem_support β.2
  have hne : (weylPart D K (piX D T q.1.2) : Equiv.Perm J) β ≠ α := by
    rw [weylPart_piX, hC]; exact opp_ne_self b α
  have hn := piX_mem_weylSub D T q.1.2
  apply commAt_of_snd
  have hL1 := lamWFun_snd_of_weyl_rep hspan α q (D.posMinusSub K α).one_mem
    (x_mem_posSub D K hβpos 0) (by rw [hq, one_mul]) (Or.inl rfl)
  have hR1 := rhoWFun_snd_of_weyl_rep hspan β q (x_mem_posSub D K hαpos 0)
    (D.posMinusSub K β).one_mem (by rw [hq, mul_one]) (Or.inl rfl)
  obtain ⟨u₁, hu₁, hd⟩ := decomp_right_weyl D K hn α β 0 0 hne (Or.inl rfl)
  obtain ⟨v₁, hv₁, hd'⟩ := decomp_left_weyl D K hn α β 0 0 hne (Or.inl rfl)
  have hL2 := lamWFun_snd_of_weyl_rep hspan α (rhoWFun T hspan β q) hu₁ (D.posSub K).one_mem
    (by rw [base_rhoWFun', hR1, piX_rhoX D T hspan, hq, hd]) (Or.inl rfl)
  have hR2 := rhoWFun_snd_of_weyl_rep hspan β (lamWFun T hspan α q) (D.posSub K).one_mem hv₁
    (by rw [base_lamWFun', hL1, piX_lamX D T hspan, hq, hd']) (Or.inl rfl)
  rw [hL2, hR2, hR1, hL1, lamX_rhoX]

theorem commAt_caseC_zero_unit (α β : b.support) (q : Sset D T) (cU : Kˣ)
    (hq : q.1.1 = D.x α 0 * piX D T q.1.2 * D.x β (cU : K))
    (hC : (q.1.2.2 : Equiv.Perm J) β = P.reflectionPerm α α) :
    CommAt T hspan α β q := by
  have := ChevalleyData.isTorsionFree_weight P
  set m := rootValue P (α : J) (T.proj q.1.2.1) with hm
  have hαpos := RootPairing.Base.isPos_of_mem_support α.2
  have hβpos := RootPairing.Base.isPos_of_mem_support β.2
  have H := caseCData_of α β q.1.2.2 hC
  have hne : (weylPart D K (piX D T q.1.2) : Equiv.Perm J) β ≠ α := by
    rw [weylPart_piX, hC]; exact opp_ne_self b α
  have hn := piX_mem_weylSub D T q.1.2
  have hm0 : (m : K) ≠ 0 := m.ne_zero
  apply commAt_of_snd
  have hL1 := lamWFun_snd_of_weyl_rep hspan α q (D.posMinusSub K α).one_mem
    (x_mem_posSub D K hβpos _) (by rw [hq, one_mul]) (Or.inl rfl)
  have hR1 := rhoWFun_snd_of_torus_rep hspan β q (x_mem_posSub D K hαpos 0)
    (D.posMinusSub K β).one_mem cU (by rw [hq, mul_one]) H.hR
  obtain ⟨v₁, hv₁, hd'⟩ := decomp_left_weyl D K hn α β 0 (cU : K) hne (Or.inl rfl)
  have hR2 := rhoWFun_snd_of_weyl_rep hspan β (lamWFun T hspan α q) (D.posSub K).one_mem hv₁
    (by rw [base_lamWFun', hL1, piX_lamX D T hspan, hq, hd'])
    (by rw [hL1, lamX_snd]; exact Or.inr H.hR')
  have ha1 : (0 : K) + -(m * ((cU⁻¹ : Kˣ) : K)) ≠ 0 := by
    rw [zero_add, neg_ne_zero]; exact mul_ne_zero hm0 (Units.ne_zero _)
  have hL2 := lamWFun_snd_of_torus_rep hspan α (rhoWFun T hspan β q)
    (D.posMinusSub K α).one_mem (x_mem_posSub D K hβpos _) (Units.mk0 _ ha1)
    (by rw [base_rhoWFun', hR1, piX_mul_theta_lift, hq]
        exact decompC_right_torus hspan q.1.2 hC 0 cU) (by rw [hR1]; exact H.hL)
  rw [hL2, hR2, hR1, hL1, lamX_of_not_isPos α q.1.2 H.hL,
    rhoX_of_isPos β (T.refl α q.1.2.1 * T.tl α, wsimple b α * q.1.2.2) H.hR']
  refine Prod.ext ?_ ?_
  swap
  · simp only
    rw [mul_assoc, wsimple_mul_mul_wsimple H.hW1]
  simp only
  rw [T.theta_lift_opp q.1.2.2 hC, ← mul_assoc, T.lift_mul_mul_lift α _ _ q.1.2.1, ← hm,
    TorusCover.tl, T.refl_mul_lift, ← hm]
  congr 1
  rw [show (-1 * m⁻¹ : Kˣ) = -m⁻¹ by unit_eq,
    show ((-cU)⁻¹ * m⁻¹ : Kˣ) = Units.mk0 _ ha1 * (m ^ 2)⁻¹ by unit_eq]
  exact (lift_identity_c (T.cocycle α) T.incl T.incl_comm (T.lift α) (T.lift_mul α) _ m).symm

theorem commAt_caseC_unit_zero (α β : b.support) (q : Sset D T) (aU : Kˣ)
    (hq : q.1.1 = D.x α (aU : K) * piX D T q.1.2 * D.x β 0)
    (hC : (q.1.2.2 : Equiv.Perm J) β = P.reflectionPerm α α) :
    CommAt T hspan α β q := by
  have := ChevalleyData.isTorsionFree_weight P
  set m := rootValue P (α : J) (T.proj q.1.2.1) with hm
  have hαpos := RootPairing.Base.isPos_of_mem_support α.2
  have hβpos := RootPairing.Base.isPos_of_mem_support β.2
  have H := caseCData_of α β q.1.2.2 hC
  have hne : (weylPart D K (piX D T q.1.2) : Equiv.Perm J) β ≠ α := by
    rw [weylPart_piX, hC]; exact opp_ne_self b α
  have hn := piX_mem_weylSub D T q.1.2
  have hm0 : (m : K) ≠ 0 := m.ne_zero
  apply commAt_of_snd
  have hL1 := lamWFun_snd_of_torus_rep hspan α q (D.posMinusSub K α).one_mem
    (x_mem_posSub D K hβpos 0) aU (by rw [hq, one_mul]) H.hL
  have hR1 := rhoWFun_snd_of_weyl_rep hspan β q (x_mem_posSub D K hαpos _)
    (D.posMinusSub K β).one_mem (by rw [hq, mul_one]) (Or.inl rfl)
  obtain ⟨u₁, hu₁, hd⟩ := decomp_right_weyl D K hn α β (aU : K) 0 hne (Or.inl rfl)
  have hL2 := lamWFun_snd_of_weyl_rep hspan α (rhoWFun T hspan β q) hu₁ (D.posSub K).one_mem
    (by rw [base_rhoWFun', hR1, piX_rhoX D T hspan, hq, hd])
    (by rw [hR1, rhoX_snd]; exact Or.inr H.hL')
  have hb2 : -(m * ((aU⁻¹ : Kˣ) : K)) + 0 ≠ 0 := by
    rw [add_zero, neg_ne_zero]; exact mul_ne_zero hm0 (Units.ne_zero _)
  have hR2 := rhoWFun_snd_of_torus_rep hspan β (lamWFun T hspan α q)
    (x_mem_posSub D K hαpos _) (D.posMinusSub K β).one_mem (Units.mk0 _ hb2)
    (by rw [base_lamWFun', hL1, piX_lift_mul, hq]
        exact decompC_left_torus hspan q.1.2 hC aU 0) (by rw [hL1]; exact H.hR)
  rw [hL2, hR2, hR1, hL1, rhoX_of_not_isPos β q.1.2 H.hR,
    lamX_of_isPos α (q.1.2.1 * T.theta (q.1.2.2 * wsimple b β) (T.tl β),
      q.1.2.2 * wsimple b β) H.hL']
  refine Prod.ext ?_ (wsimple_mul_mul_wsimple H.hW1)
  simp only
  have htl : T.theta (q.1.2.2 * wsimple b β) (T.tl β) = T.tl α := by
    rw [TorusCover.tl, TorusCover.tl, T.theta_lift _ H.hτ]
  rw [map_mul, htl, T.refl_tl, TorusCover.tl, T.refl_mul_lift, ← hm, T.theta_lift_opp q.1.2.2 hC,
    T.lift_mul_mul_lift α _ _ q.1.2.1, ← hm]
  congr 1
  rw [show (-1 * m⁻¹ : Kˣ) = -m⁻¹ by unit_eq,
    show ((-Units.mk0 _ hb2)⁻¹ * m⁻¹ : Kˣ) = aU * (m ^ 2)⁻¹ by unit_eq]
  exact lift_identity_c (T.cocycle α) T.incl T.incl_comm (T.lift α) (T.lift_mul α) aU m

theorem commAt_caseC_unit_unit (α β : b.support) (q : Sset D T) (aU cU : Kˣ)
    (hq : q.1.1 = D.x α (aU : K) * piX D T q.1.2 * D.x β (cU : K))
    (hC : (q.1.2.2 : Equiv.Perm J) β = P.reflectionPerm α α) :
    CommAt T hspan α β q := by
  have := ChevalleyData.isTorsionFree_weight P
  set m := rootValue P (α : J) (T.proj q.1.2.1) with hm
  have hαpos := RootPairing.Base.isPos_of_mem_support α.2
  have hβpos := RootPairing.Base.isPos_of_mem_support β.2
  have H := caseCData_of α β q.1.2.2 hC
  have hm0 : (m : K) ≠ 0 := m.ne_zero
  have ha0 : (aU : K) ≠ 0 := aU.ne_zero
  have hc0 : (cU : K) ≠ 0 := cU.ne_zero
  apply commAt_of_snd
  have hL1 := lamWFun_snd_of_torus_rep hspan α q (D.posMinusSub K α).one_mem
    (x_mem_posSub D K hβpos _) aU (by rw [hq, one_mul]) H.hL
  have hR1 := rhoWFun_snd_of_torus_rep hspan β q (x_mem_posSub D K hαpos _)
    (D.posMinusSub K β).one_mem cU (by rw [hq, mul_one]) H.hR
  have hdL : (lamWFun T hspan α q).1.1 = D.x α (-((aU⁻¹ : Kˣ) : K)) *
      piX D T (lamWFun T hspan α q).1.2 * D.x β (-(m * ((aU⁻¹ : Kˣ) : K)) + cU) * 1 := by
    rw [base_lamWFun', hL1, piX_lift_mul, hq]
    exact decompC_left_torus hspan q.1.2 hC aU cU
  have hdR : (rhoWFun T hspan β q).1.1 = 1 * (D.x α (aU + -(m * ((cU⁻¹ : Kˣ) : K))) *
      piX D T (rhoWFun T hspan β q).1.2 * D.x β (-((cU⁻¹ : Kˣ) : K))) := by
    rw [base_rhoWFun', hR1, piX_mul_theta_lift, hq]
    exact decompC_right_torus hspan q.1.2 hC aU cU
  have hrel : -(m * ((aU⁻¹ : Kˣ) : K)) + cU = 0 ↔ (aU : K) + -(m * ((cU⁻¹ : Kˣ) : K)) = 0 := by
    simp only [Units.val_inv_eq_inv_val]
    constructor <;> intro h
    · have : (cU : K) = m * (aU : K)⁻¹ := by linear_combination h
      rw [this]; field_simp; ring
    · have : (aU : K) = m * (cU : K)⁻¹ := by linear_combination h
      rw [this]; field_simp; ring
  by_cases hb2 : -(m * ((aU⁻¹ : Kˣ) : K)) + cU = 0
  · have ha1 := hrel.1 hb2
    have hL2 := lamWFun_snd_of_weyl_rep hspan α (rhoWFun T hspan β q)
      (D.posMinusSub K α).one_mem (x_mem_posSub D K hβpos _) hdR (Or.inl ha1)
    have hR2 := rhoWFun_snd_of_weyl_rep hspan β (lamWFun T hspan α q)
      (x_mem_posSub D K hαpos _) (D.posMinusSub K β).one_mem hdL (Or.inl hb2)
    rw [hL2, hR2, hR1, hL1,
      lamX_of_not_isPos α (q.1.2.1 * T.theta q.1.2.2 (T.lift β (-cU)), q.1.2.2) H.hL,
      rhoX_of_not_isPos β (T.lift α (-aU⁻¹) * q.1.2.1, q.1.2.2) H.hR]
    refine Prod.ext ?_ H.hW1.symm
    simp only
    rw [TorusCover.tl, TorusCover.tl, T.theta_lift _ H.hτ]
    congr 1
    rw [map_mul, T.theta_lift_opp q.1.2.2 hC, T.refl_lift_self, T.refl_mul_lift, ← hm]
    congr 1
    congr 1
    apply Units.ext
    have hc' : (cU : K) = m * (aU : K)⁻¹ := by
      rw [Units.val_inv_eq_inv_val] at hb2; linear_combination hb2
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mul, inv_inv, hc']
    field_simp
  · have ha1 := mt hrel.2 hb2
    have hr : (aU : K) * cU - m ≠ 0 := by
      intro h; apply hb2
      rw [Units.val_inv_eq_inv_val]
      field_simp
      linear_combination h
    set rU := Units.mk0 ((aU : K) * cU - m) hr with hrU
    have hbv : -(m * ((aU⁻¹ : Kˣ) : K)) + cU = ((rU * aU⁻¹ : Kˣ) : K) := by
      simp only [hrU, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
      field_simp; ring
    have hav : (aU : K) + -(m * ((cU⁻¹ : Kˣ) : K)) = ((rU * cU⁻¹ : Kˣ) : K) := by
      simp only [hrU, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
      field_simp; ring
    rw [hbv] at hdL hb2
    rw [hav] at hdR ha1
    have hL2 := lamWFun_snd_of_torus_rep hspan α (rhoWFun T hspan β q)
      (D.posMinusSub K α).one_mem (x_mem_posSub D K hβpos _) (rU * cU⁻¹) hdR
      (by rw [hR1]; exact H.hL)
    have hR2 := rhoWFun_snd_of_torus_rep hspan β (lamWFun T hspan α q)
      (x_mem_posSub D K hαpos _) (D.posMinusSub K β).one_mem (rU * aU⁻¹) hdL
      (by rw [hL1]; exact H.hR)
    rw [hL2, hR2, hR1, hL1]
    refine Prod.ext ?_ rfl
    simp only
    rw [T.theta_lift_opp q.1.2.2 hC, T.theta_lift_opp q.1.2.2 hC, ← mul_assoc,
      T.lift_mul_mul_lift α _ _ q.1.2.1, T.lift_mul_mul_lift α _ _ q.1.2.1, ← hm]
    congr 1
    rw [show -(rU * cU⁻¹)⁻¹ = -cU * rU⁻¹ by unit_eq,
      show (-cU)⁻¹ * m⁻¹ = -(cU * m)⁻¹ by unit_eq,
      show (-(rU * aU⁻¹))⁻¹ * m⁻¹ = -aU * m⁻¹ * rU⁻¹ by unit_eq]
    exact (lift_identity_d (T.cocycle α) T.incl T.incl_comm (T.lift α) (T.lift_mul α)
      aU cU m rU (by simp [hrU])).symm

theorem commAt_caseC (α β : b.support) (q : Sset D T) (a c : K)
    (hq : q.1.1 = D.x α a * piX D T q.1.2 * D.x β c)
    (hC : (q.1.2.2 : Equiv.Perm J) β = P.reflectionPerm α α) :
    CommAt T hspan α β q := by
  by_cases ha : a = 0 <;> by_cases hc : c = 0
  · subst ha; subst hc; exact commAt_caseC_zero_zero hspan α β q hq hC
  · subst ha
    exact commAt_caseC_zero_unit hspan α β q (Units.mk0 c hc) hq hC
  · subst hc
    exact commAt_caseC_unit_zero hspan α β q (Units.mk0 a ha) hq hC
  · exact commAt_caseC_unit_unit hspan α β q (Units.mk0 a ha) (Units.mk0 c hc) hq hC

/-- **The commutation of the left and right Weyl operators** (the analogue of Matsumoto's §7,
printed p. 46): `λ_α` and `ρ_β` commute. -/
theorem lamWFun_rhoWFun (α β : b.support) (q : Sset D T) :
    lamWFun T hspan α (rhoWFun T hspan β q) = rhoWFun T hspan β (lamWFun T hspan α q) := by
  refine commAt_of_rep hspan α β (fun q a c hq => ?_) q
  by_cases hB : (q.1.2.2 : Equiv.Perm J) β = α
  · exact commAt_caseB hspan α β q a c hq hB
  by_cases hC : (q.1.2.2 : Equiv.Perm J) β = P.reflectionPerm α α
  · exact commAt_caseC hspan α β q a c hq hC
  · exact commAt_caseA hspan α β q a c hq hB hC

end Sset

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
