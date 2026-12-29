import Langlands.Endoscopy.CoTempered.FlagSource
import Langlands.Endoscopy.CoTempered.FlagFamily

/-! # The six integral chambers from the initial Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

open FlagLiftProducts
local notation "Y" => H.diagram
local notation "P₂" => (Y).P₂
local notation "P₁" => (Y).P₁
local notation "P₀" => (Y).P₀
local notation "U₂" => (P₂).translate (Y).w₂
local notation "U₁" => (Y).wP₁
local notation "a₀" => (Y).reorder.change.w
local notation "b₀" => (Y).long.change.w
local notation "c₀" => (Y).bottom.change.w
local notation "s₀" => (Y).sorted.change.w
local notation "a₁" => (Y).reorder'.change.w
local notation "b₁" => (Y).long'.change.w
local notation "l₀" => FlagLiftProducts.join (a₀) (b₀)
local notation "l₁" => FlagLiftProducts.join (s₀) (a₁)
local notation "d₀" => FlagLiftProducts.join (l₀) (c₀)
local notation "d₁" => FlagLiftProducts.join (l₁) (b₁)
local notation "Λ" => Parameters X.b k

theorem joint_lift : (d₀) = (d₁) := by
  suffices ∀ r s : Lift (P₂).D (Y).wP₀.D, r.rep = s.rep → r = s from this _ _ H.product
  rintro ⟨r,_⟩ ⟨s,_⟩ h
  change r = s at h
  subst s
  rfl

/-- The six flags reached from the initial parabolic, including a single
common endpoint. -/
def visited : Set (LeviParabolic (P₂).D.M) :=
  {Q | Q = (P₂).D.toLevi ∨ Q = (a₀).pullback ∨ Q = (l₀).pullback ∨
    Q = (s₀).pullback ∨ Q = (l₁).pullback ∨ Q = (d₀).pullback}

private theorem end_mem : (d₁).pullback ∈ H.visited := by
  rw [← H.joint_lift]
  exact .inr (.inr (.inr (.inr (.inr rfl))))

private theorem action_of_id {G' : Type u} [Group G'] [TopologicalSpace G']
    [LocallyCompactSpace G'] [NonarchimedeanGroup G'] {A' B' : Parabolic G'}
    {W : Type v} [AddCommGroup W] [Module ℂ W]
    {r : Representation ℂ A'.M W} {t : Representation ℂ B'.M W}
    (w : Lift A' B') (i : (w.act r).Equiv t) (hi : ∀ v, i v = v) : t = w.act r := by
  ext m v
  have h : i (w.act r m v) = t m (i v) := LinearMap.congr_fun (i.isIntertwining' m) v
  rw [hi,hi] at h
  exact h.symm

abbrev sourceRep (p : Λ) : Representation ℂ (P₂).D.M π := (P₂).mixedRep p

abbrev firstRep (p : Λ) : Representation ℂ (P₁).D.M π := (P₁).mixedRep p

abbrev leftRep (p : Λ) : Representation ℂ (P₀).D.M π := (P₀).mixedRep p

abbrev acrossRep (p : Λ) : Representation ℂ (U₂).D.M π := (U₂).mixedRep p

abbrev rightRep (p : Λ) : Representation ℂ (U₁).D.M π := (U₁).mixedRep p

theorem firstAct (p : Λ) : H.firstRep p = (a₀).act (H.sourceRep p) :=
  action_of_id (W := π) (r := H.sourceRep p) (t := H.firstRep p)
    (a₀) ((Y).reorder.change.identify p) (H.reorder_apply p)

theorem acrossAct (p : Λ) : H.acrossRep p = (s₀).act (H.sourceRep p) :=
  action_of_id (W := π) (r := H.sourceRep p) (t := H.acrossRep p)
    (s₀) ((Y).sorted.change.identify p) ((Y).topId p)

theorem leftAct (p : Λ) : H.leftRep p = (l₀).act (H.sourceRep p) :=
  join_act (V := π) (π := H.sourceRep) (σ := H.firstRep) (τ := H.leftRep)
    (a₀) (b₀) H.firstAct (fun q =>
    action_of_id (W := π) (r := H.firstRep q) (t := H.leftRep q)
    (b₀) ((Y).long.change.identify q) (H.long_apply q)) p

theorem rightAct (p : Λ) : H.rightRep p = (l₁).act (H.sourceRep p) :=
  join_act (V := π) (π := H.sourceRep) (σ := H.acrossRep) (τ := H.rightRep)
    (s₀) (a₁) H.acrossAct (fun q =>
    action_of_id (W := π) (r := H.acrossRep q) (t := H.rightRep q)
    (a₁) ((Y).reorder'.change.identify q) (H.right_apply q)) p

/-- Initial comparisons of the six integrals against translations of a
single same-Levi family. The vertical arrows have trivial left factor. -/
structure Entries (J : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)) (κ : Λ → ℂ) where
  a : (Y).reorder.Entry J 1
  b : (Y).long.Entry (along (V := π) (π₁ := H.sourceRep) (σ₁ := H.firstRep) (a₀) H.firstAct J) 1
  c : (Y).bottom.Entry (along (V := π) (π₁ := H.sourceRep) (σ₁ := H.leftRep) (l₀) H.leftAct J) κ
  s : (Y).sorted.Entry J κ
  a' : (Y).reorder'.Entry (along (V := π) (π₁ := H.sourceRep) (σ₁ := H.acrossRep) (s₀) H.acrossAct J) 1
  b' : (Y).long'.Entry (along (V := π) (π₁ := H.sourceRep) (σ₁ := H.rightRep) (l₁) H.rightAct J) 1

/-- Restrict at the initial flag and transport at every other source. -/
def Entries.chambers {J : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)} {κ : Λ → ℂ}
    (E : H.Entries J κ) (hk : D.g ∈ C.K) (hκ : AnalyticOnNhd ℂ κ Set.univ)
    (hJ : SameLeviFamily.MeromorphicOn C.K.toSubgroup H.visited H.sourceRep J) :
    (Y).Chambers := by
  have ha : (a₀).pullback ∈ H.visited := .inr (.inl rfl)
  have hb : (l₀).pullback ∈ H.visited := .inr (.inr (.inl rfl))
  have hs : (s₀).pullback ∈ H.visited := .inr (.inr (.inr (.inl rfl)))
  have ht : (l₁).pullback ∈ H.visited := .inr (.inr (.inr (.inr (.inl rfl))))
  have hc : (d₀).pullback ∈ H.visited := .inr (.inr (.inr (.inr (.inr rfl))))
  have h1 : AnalyticOnNhd ℂ (1 : Λ → ℂ) Set.univ := analyticOnNhd_const
  have ka : (a₀).rep ∈ C.K := C.K.one_mem
  have kb : (l₀).rep ∈ C.K := C.K.mul_mem C.K.one_mem C.K.one_mem
  have ks : (s₀).rep ∈ C.K := H.top_rep.symm ▸ hk
  have kt : (l₁).rep ∈ C.K := C.K.mul_mem (H.right_rep.symm ▸ C.K.one_mem) ks
  exact ⟨E.a.chamber h1 hJ (.inl rfl) ha,
    E.b.chamber h1 (along_meromorphic (V := π) (π := H.sourceRep) (σ := H.firstRep)
      (a₀) (b₀) H.firstAct J ka hJ ha hb)
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    E.c.chamber hκ (along_meromorphic (V := π) (π := H.sourceRep) (σ := H.leftRep)
      (l₀) (c₀) H.leftAct J kb hJ hb hc)
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    E.s.chamber hκ hJ (.inl rfl) hs,
    E.a'.chamber h1 (along_meromorphic (V := π) (π := H.sourceRep) (σ := H.acrossRep)
      (s₀) (a₁) H.acrossAct J ks hJ hs ht)
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    E.b'.chamber h1 (along_meromorphic (V := π) (π := H.sourceRep) (σ := H.rightRep)
      (l₁) (b₁) H.rightAct J kt hJ ht H.end_mem)
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

private theorem natural_along {G' : Type u} [Group G'] [TopologicalSpace G']
    [LocallyCompactSpace G'] [NonarchimedeanGroup G'] {A' B' C' : Parabolic G'}
    {W : Type v} [AddCommGroup W] [Module ℂ W] {I : Type}
    {r : I → Representation ℂ A'.M W} {t : I → Representation ℂ B'.M W}
    (w : Lift A' B') (f : Lift B' C') (act : ∀ p, t p = w.act (r p))
    (J : ∀ p, SameLeviFamily A'.M (r p)) (p : I) :
    NaturalAt (D := A') (E := B') w.rep (J p) (along w act J p) w.pullback
      (FlagLiftProducts.join w f).pullback B'.toLevi f.pullback := by
  let m := literal (a := w) (b := f) (w := FlagLiftProducts.join w f) rfl
  exact (naturalAt_iff (act p) w.transports_pullback m.transports_pullback _ _).mpr
    (along_conjugates w act J p _ _ _ _ _ _)

private theorem first_test {J : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)} {κ : Λ → ℂ}
    (E : H.Entries J κ) (hk : D.g ∈ C.K) (hκ : AnalyticOnNhd ℂ κ Set.univ)
    (hJ : SameLeviFamily.MeromorphicOn C.K.toSubgroup H.visited H.sourceRep J)
    (p : Λ) (hm : (J p).MultiplicativeOn H.visited) :
    let P := H.chains (Entries.chambers H E hk hκ hJ) p
    P.a.Tests P.b := by
  let L := Entries.chambers H E hk hκ hJ
  let P := H.chains L p
  change P.a.Tests P.b
  have h₀ : (P₂).D.toLevi ∈ H.visited := .inl rfl
  have ha : (a₀).pullback ∈ H.visited := .inr (.inl rfl)
  have hb : (l₀).pullback ∈ H.visited := .inr (.inr (.inl rfl))
  refine ⟨hm _ h₀ _ ha _ hb, ?_⟩
  dsimp only [P, chains, Arrow.ofIdentity, Arrow.through, L, Entries.chambers, Series.IntegralData.Entry.chamber]
  exact natural_along (r := H.sourceRep) (t := H.firstRep) (a₀) (b₀) H.firstAct J p

private theorem left_test {J : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)} {κ : Λ → ℂ}
    (E : H.Entries J κ) (hk : D.g ∈ C.K) (hκ : AnalyticOnNhd ℂ κ Set.univ)
    (hJ : SameLeviFamily.MeromorphicOn C.K.toSubgroup H.visited H.sourceRep J)
    (p : Λ) (hm : (J p).MultiplicativeOn H.visited) :
    let P := H.chains (Entries.chambers H E hk hκ hJ) p
    (P.a.through P.b).Tests P.c := by
  let L := Entries.chambers H E hk hκ hJ
  let P := H.chains L p
  change (P.a.through P.b).Tests P.c
  have h₀ : (P₂).D.toLevi ∈ H.visited := .inl rfl
  have hb : (l₀).pullback ∈ H.visited := .inr (.inr (.inl rfl))
  have hc : (d₀).pullback ∈ H.visited := .inr (.inr (.inr (.inr (.inr rfl))))
  refine ⟨hm _ h₀ _ hb _ hc, ?_⟩
  dsimp only [P, chains, Arrow.ofIdentity, Arrow.through, L, Entries.chambers, Series.IntegralData.Entry.chamber]
  exact natural_along (r := H.sourceRep) (t := H.leftRep) (l₀) (c₀) H.leftAct J p

private theorem at_three {G' : Type u} [Group G'] [TopologicalSpace G']
    [LocallyCompactSpace G'] [NonarchimedeanGroup G']
    {A' B' C' : Inducing.{u,v} G'} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {X' : Vertex W A'} {Y' : Vertex W B'} {Z' : Vertex W C'}
    (r : Arrow X' Y') (s : Arrow Y' Z') {S : Set (LeviParabolic X'.D.M)}
    (hm : r.R.MultiplicativeOn S)
    (h₀ : X'.D.toLevi ∈ S) (h₁ : r.a.pullback ∈ S) (h₂ : (r.through s).a.pullback ∈ S)
    (hn : NaturalAt (D := X'.D) (E := Y'.D) r.a.rep r.R s.R r.a.pullback
      (r.through s).a.pullback Y'.D.toLevi s.a.pullback) : r.Tests s :=
  ⟨hm _ h₀ _ h₁ _ h₂, hn⟩

private theorem across_reduce (L : (Y).Chambers) (p : Λ)
    (hm : (L.s.J p).MultiplicativeOn H.visited)
    (hn : NaturalAt (D := (P₂).D) (E := (U₂).D) (π := H.sourceRep p) (σ := H.acrossRep p)
      (s₀).rep (L.s.J p) (L.a'.J p) (s₀).pullback (FlagLiftProducts.join (s₀) (a₁)).pullback
      (U₂).D.toLevi (a₁).pullback) :
    let P := H.chains L p
    P.s.Tests P.a' := by
  let P := H.chains L p
  change P.s.Tests P.a'
  have h₀ : (P₂).D.toLevi ∈ H.visited := .inl rfl
  have hs : (s₀).pullback ∈ H.visited := .inr (.inr (.inr (.inl rfl)))
  have ht : (l₁).pullback ∈ H.visited := .inr (.inr (.inr (.inr (.inl rfl))))
  exact at_three P.s P.a' (S := H.visited) hm h₀ hs ht hn

private theorem across_test {J : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)}
    (L : (Y).Chambers) (p : Λ) (hm : (J p).MultiplicativeOn H.visited)
    (src : L.s.J p = J p)
    (dst : L.a'.J p = along (π₁ := H.sourceRep) (σ₁ := H.acrossRep) (s₀) H.acrossAct J p) :
    let P := H.chains L p
    P.s.Tests P.a' := by
  apply H.across_reduce L p
  · rw [src]
    exact hm
  · rw [src, dst]
    exact natural_along (r := H.sourceRep) (t := H.acrossRep) (s₀) (a₁) H.acrossAct J p

private theorem right_reduce (L : (Y).Chambers) (p : Λ)
    (hm : (L.s.J p).MultiplicativeOn H.visited)
    (hn : NaturalAt (D := (P₂).D) (E := (U₁).D) (π := H.sourceRep p) (σ := H.rightRep p)
      (l₁).rep (L.s.J p) (L.b'.J p) (l₁).pullback (FlagLiftProducts.join (l₁) (b₁)).pullback
      (U₁).D.toLevi (b₁).pullback) :
    let P := H.chains L p
    (P.s.through P.a').Tests P.b' := by
  let P := H.chains L p
  change (P.s.through P.a').Tests P.b'
  have h₀ : (P₂).D.toLevi ∈ H.visited := .inl rfl
  have ht : (l₁).pullback ∈ H.visited := .inr (.inr (.inr (.inr (.inl rfl))))
  exact at_three (P.s.through P.a') P.b' (S := H.visited) hm h₀ ht H.end_mem hn

private theorem right_test {J : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)}
    (L : (Y).Chambers) (p : Λ) (hm : (J p).MultiplicativeOn H.visited)
    (src : L.s.J p = J p)
    (dst : L.b'.J p = along (π₁ := H.sourceRep) (σ₁ := H.rightRep) (l₁) H.rightAct J p) :
    let P := H.chains L p
    (P.s.through P.a').Tests P.b' := by
  apply H.right_reduce L p
  · rw [src]
    exact hm
  · rw [src, dst]
    exact natural_along (r := H.sourceRep) (t := H.rightRep) (l₁) (b₁) H.rightAct J p

/-- All four products follow from multiplicativity at the initial flag. -/
theorem Entries.localProducts {J : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)} {κ : Λ → ℂ}
    (E : H.Entries J κ) (hk : D.g ∈ C.K) (hκ : AnalyticOnNhd ℂ κ Set.univ)
    (hJ : SameLeviFamily.MeromorphicOn C.K.toSubgroup H.visited H.sourceRep J)
    (mul : OffZeros (fun p => (∀ i, (p i).re = 0) → (J p).MultiplicativeOn H.visited)) :
    H.LocalProducts (Entries.chambers H E hk hκ hJ) := by
  apply mul.imp
  intro p hp hi
  have hm := hp hi
  let L := Entries.chambers H E hk hκ hJ
  refine ⟨rfl,H.tests L p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_⟩
  · exact first_test H E hk hκ hJ p hm
  · exact left_test H E hk hκ hJ p hm
  · refine across_test H (J := J) L p hm rfl ?_
    dsimp only [L, Entries.chambers, Series.IntegralData.Entry.chamber]
  · refine right_test H (J := J) L p hm rfl ?_
    dsimp only [L, Entries.chambers, Series.IntegralData.Entry.chamber]

/-- The witnesses used by the specialization on the marked diagram. -/
theorem Entries.products {J : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)} {κ : Λ → ℂ}
    (E : H.Entries J κ) (hk : D.g ∈ C.K) (hκ : AnalyticOnNhd ℂ κ Set.univ)
    (hJ : SameLeviFamily.MeromorphicOn C.K.toSubgroup H.visited H.sourceRep J)
    (mul : OffZeros (fun p => (∀ i, (p i).re = 0) → (J p).MultiplicativeOn H.visited)) :
    OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty ((Y).upper.rectangle p).FourProducts) :=
  H.products (Entries.chambers H E hk hκ hJ) (Entries.localProducts H E hk hκ hJ mul)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
