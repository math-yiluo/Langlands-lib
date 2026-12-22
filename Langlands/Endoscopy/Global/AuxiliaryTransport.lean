import Langlands.Endoscopy.Global.SetupChange
import Langlands.Endoscopy.Global.JointConjugacy
import Langlands.Endoscopy.Global.CentralTranslations

/-! # Change of auxiliary data on finite and adelic tests -/

noncomputable section

open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

/-- The identity on tests when the ordinary orbital data agree. -/
def PlaceTests.Source.identification {A : PlaceTests F} {a a' : A.Source} (e : a' = a) :
    a.family.TestMap a'.family where
  op _ := LinearMap.id
  units := Filter.Eventually.of_forall fun _ => rfl
  descends i := by
    subst a'
    exact (OrbitalFamily.TestMap.id a.family).descends i

theorem PlaceTests.Source.identification_adelic {A : PlaceTests F} {a a' : A.Source}
    (e : a' = a) (I J : Finset (Block F)) (x : a.family.Test I) :
    (identification e).adelic I J x = RestrictedTensor.change (K := ℂ) I J A.unit A.unit
      (Filter.Eventually.of_forall fun _ => rfl) x := by
  subst a'
  rfl

variable {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G} {R : Realization d}
  {ζ : Z.Character} {T T' : TransferSetup R ζ}

namespace TransferSetup

/-- Pull a test back along the auxiliary homomorphism and multiply by the
character of the change of embedding. Outside a finite set require compatibility
of the levels and of their saturations by the central tori. -/
structure WeightedPullback (m : T'.aux.Map T.aux) where
  χ : ∀ v, (T'.aux.localTarget v).points →* ℂˣ
  op : ∀ i, T.target.Local i →ₗ[ℂ] T'.target.Local i
  finite : ∀ (p : FinitePlace F) (g : (T.target (.inr p)).Test) y,
    (T'.target (.inr p)).eval () y (op (some p) g) =
      (χ (.inr p) y).val * (T.target (.inr p)).eval () (m.localPoints (.inr p) y) g
  joint : ∀ (g : T.target.infinite.Test) (y : T'.target.infinite.Points (fun _ => ())),
    ((op none g) (fun _ => ())).val y = (∏ w, (χ (.inl w) (y w)).val) *
      (g (fun _ => ())).val (fun w => m.localPoints (.inl w) (y w))
  integral : ∃ E : Finset (Place F), ∀ v ∉ E,
    (∀ y ∈ (T'.target v).K (), m.localPoints v y ∈ (T.target v).K () ∧ χ v y = 1) ∧
    ∀ y, (∃ z, (T.target v).embed () z * m.localPoints v y ∈ (T.target v).K ()) →
      ∃ z', (T'.target v).embed () z' * y ∈ (T'.target v).K ()

variable {m : T'.aux.Map T.aux}

/-- The scalar on a row is evaluated on its auxiliary point. -/
def WeightedPullback.scalar (P : WeightedPullback m) (v : Place F)
    (q : ((T'.withSource T.sourceLevels).locus v).regular) : ℂ :=
  (P.χ v q.val.2.val).val

theorem WeightedPullback.units (P : WeightedPullback m) (E : TransferData T)
    (E' : TransferData (T'.withSource T.sourceLevels)) :
    ∀ᶠ i in Filter.cofinite, P.op i (T.target.unit i) = T'.target.unit i := by
  obtain ⟨V, hV⟩ := P.integral
  apply Filter.eventually_cofinite.mpr
  apply (blocks (V ∪ E.exceptional ∪ E'.exceptional)).finite_toSet.subset
  rintro (_ | p) h
  · exact none_mem_blocks _
  by_contra hp
  simp only [Finset.mem_coe, some_mem_blocks, Finset.mem_union,
    not_or] at hp
  have hu := T.target.unit_spec (E.targetGood p hp.1.2).1
  have hu' := T'.target.unit_spec (E'.targetGood p hp.2).1
  obtain ⟨hk, hz⟩ := hV _ hp.1.1
  apply h
  apply (T'.target (.inr p)).unit_unique _ hu'
  rintro ⟨⟩
  constructor
  · intro y hy
    obtain ⟨hm, hc⟩ := hk y hy
    rw [P.finite, hc, (hu ()).1 _ hm, Units.val_one, one_mul]
  · intro y hy
    rw [P.finite] at hy
    exact hz y ((hu ()).2 _ (right_ne_zero_of_mul hy))

end TransferSetup

open TransferSetup

namespace TransferData

variable (E : TransferData T) (E' : TransferData (T'.withSource T.sourceLevels))
  (hs : Realization.Auxiliary.StronglyRegularStatement (F := F))
  {m : T'.aux.Map T.aux} (P : WeightedPullback m)

/-- The normalized factor and stable orbital comparisons. The source orbital
data are fixed. No agreement of transversals is needed. -/
structure AuxiliaryComparison : Prop where
  ordinary : E'.ordinary = E.ordinary
  factors : ∀ v q p, (E'.factors v).Δ q p =
    P.scalar v q * (E.factors v).Δ (rowMap hs m v q) p
  finite : ∀ (p : FinitePlace F) (g : (T.target (.inr p)).Test) q,
    (E'.stable.atPlace (.inr p)).orbital q.val (P.op (some p) g) =
      P.scalar (.inr p) q * (E.stable.atPlace (.inr p)).orbital (rowMap hs m (.inr p) q).val g
  joint : ∀ (g : T.target.infinite.Test)
      (q : InfiniteData.regular (A := T.source.infinite) (B := T'.target.infinite)
        (fun w => (T'.withSource T.sourceLevels).locus (.inl w))),
    E'.stable.orbital none q.val (P.op none g) =
      InfiniteData.scalar (fun w => P.scalar (.inl w)) q *
        E.stable.orbital none (InfiniteData.regularMap (fun w => rowMap hs m (.inl w)) q).val g

namespace AuxiliaryComparison

variable {E E' hs P} (C : E.AuxiliaryComparison E' hs P)

include C in
theorem localMatch (i : Block F) (f : T.source.Local i) (g : T.target.Local i)
    (e : E.matrix.family.MatchesLocal i f g) : E'.matrix.family.MatchesLocal i f (P.op i g) := by
  cases i with
  | some p =>
    intro q
    have h := match_of_map hs m (.inr p) _ _ (E.ordinary.atPlace (.inr p))
      (E.stable.atPlace (.inr p)) (E'.stable.atPlace (.inr p)) (E.classes _) (E'.classes _)
      (P.scalar _) (C.factors _) (C.finite p g) (f := f) e q
    rw [← C.ordinary] at h
    exact h
  | none =>
    intro q
    have h := InfiniteData.match_of_comparison_ne_zero
      (A := T.source.infinite) (B := T.target.infinite) (B' := T'.target.infinite)
      (L := fun w => T.locus (.inl w)) (L' := fun w => (T'.withSource T.sourceLevels).locus (.inl w))
      E.ordinary.joint (fun w => E.factors (.inl w)) (fun w => E.stable.atPlace (.inl w))
      E.stable.joint (fun w => E.classes (.inl w)) (fun w => E'.factors (.inl w))
      (fun w => rowMap hs m (.inl w)) (fun w => P.scalar (.inl w)) (fun w => C.factors (.inl w))
      (fun _ _ => Units.ne_zero _) (fun w => E'.stable.atPlace (.inl w)) E'.stable.joint
      (fun w => E'.classes (.inl w)) (f := f) (g := g) (g' := P.op none g) (C.joint g) e q
    rw [← C.ordinary] at h
    exact h

variable (H : E.Hypotheses) (K : E'.Hypotheses)

/-- The same source tests, viewed with the second choice of ordinary data. -/
def source : E.ordinary.family.TestMap E'.ordinary.family :=
  PlaceTests.Source.identification C.ordinary

set_option maxHeartbeats 600000 in
/-- The induced map of test families on the auxiliary side. -/
def target : E.stable.family.TestMap E'.stable.family where
  op := P.op
  units := P.units E E'
  descends i := by
    apply (E.inputs H).stableDescends (E'.inputs K) i (C.source.op i)
    intro f g h
    exact C.localMatch i f g h

theorem transports : E.matrix.family.Transports E'.matrix.family C.source (C.target H K) :=
  fun i f g h => C.localMatch i f g h

theorem atPlaces {V : Finset (Place F)} (hV : E'.exceptional ⊆ V)
    {f : T.source.At V} {g : T.target.At V} (e : IsTransferAt E V f g) :
    IsTransferAt E' V f ((C.target H K).finite (blocks V) g) := by
  have t := (C.transports H K).finite (E.inputs H) (E'.inputs K) e.2
  have he : C.source.finite (blocks V) f = f :=
    OrbitalFamily.TestMap.id_finite (A := E.ordinary.family) (blocks V) f
  rw [he] at t
  exact ⟨hV, t⟩

theorem adelic {f : T.source.Test E.exceptional} {g : T.target.Test E.exceptional}
    (e : IsTransfer E f g) :
    IsTransfer E' (C.source.adelic E.indices E'.indices f)
      ((C.target H K).adelic E.indices E'.indices g) :=
  (C.transports H K).adelic (E.inputs H) (E'.inputs K) (x := f) (y := g) e

theorem transpose (s : E'.stable.family.Q E'.indices →ₗ[ℂ] ℂ) (x : E.ordinary.family.Q E.indices) :
    E'.pullback K s (C.source.adelicQ E.indices E'.indices x) =
      E.pullback H (s.comp ((C.target H K).adelicQ E.indices E'.indices)) x :=
  LinearMap.congr_fun ((C.transports H K).transpose (E.inputs H) (E'.inputs K) s) x

end AuxiliaryComparison
end TransferData
end Langlands.Endoscopy.Global
