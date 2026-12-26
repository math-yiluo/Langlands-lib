import Langlands.Stabilization.Global.HeckeTerm

/-! # Transfer of one stable level expansion to the ambient level -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open HeckeSpectrum

namespace HeckeSpectrum
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

theorem includeLevel_add {U : HeckeSpectrum F G} {D : HeckeData F G} {S : Finset (FinitePlace F)}
    (f f' : D.atLevel U.K S) : includeLevel (f + f') = includeLevel f + includeLevel f' := rfl

theorem includeLevel_smul {U : HeckeSpectrum F G} {D : HeckeData F G} {S : Finset (FinitePlace F)}
    (c : ℂ) (f : D.atLevel U.K S) : includeLevel (c • f) = c • includeLevel f := rfl

/-- The characteristic function of a central double coset `z K = K z K`, with the
singleton transversal `{z}`. -/
def centralTest (U : HeckeSpectrum F G) {S : Finset (FinitePlace F)} {v : FinitePlace F}
    (hv : v ∉ S) (z : Subgroup.center (PlaceGroupPoints F G (.inr v))) : U.BasisTest S where
  v := v
  outside := hv
  g := z.val
  reps := {z.val}
  transversal := by
    have hz := Subgroup.mem_center_iff.mp z.property
    refine ⟨fun x hx => ⟨1, one_mem _, 1, one_mem _, by simp [Finset.mem_singleton.mp hx]⟩,
      fun k₁ hk₁ k₂ hk₂ => ⟨z.val, ⟨Finset.mem_singleton_self _, ?_⟩,
        fun x hx => Finset.mem_singleton.mp hx.1⟩⟩
    have e : z.val⁻¹ * (k₁ * z.val * k₂) = k₁ * k₂ := by
      rw [hz k₁]; group
    rw [e]
    exact mul_mem hk₁ hk₂

/-- Convolution with a central double coset whose adelic image lies in the
prescribed central subgroup multiplies a test by the value of the character. -/
theorem centralTest_apply (U : HeckeSpectrum F G) {D : HeckeData F G}
    {S : Finset (FinitePlace F)} {v : FinitePlace F} (hv : v ∉ S)
    (z : Subgroup.center (PlaceGroupPoints F G (.inr v))) (w : D.X)
    (hw : w.val = atOnePlace F G v z.val) {f : AdelicGroupPoints F G → ℂ} (hf : f ∈ D.space) :
    (U.centralTest hv z).apply f = (D.χ w).val • f := by
  funext y
  simp only [BasisTest.apply, centralTest, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
  rw [← hw]
  have hc : w.val⁻¹ * y = y * (w⁻¹).val :=
    (Subgroup.mem_center_iff.mp (D.central (w⁻¹).property) y).symm
  rw [hc, hf.2.2.1 y w⁻¹, map_inv, inv_inv, mul_comm]

/-- The characteristic function of one double coset at a place outside `S`. -/
def basisAt (U : HeckeSpectrum F G) {S : Finset (FinitePlace F)} {v : FinitePlace F}
    (hv : v ∉ S) (y : PlaceGroupPoints F G (.inr v)) (r : Finset (PlaceGroupPoints F G (.inr v)))
    (h : IsDoubleCosetTransversal (U.K v).toSubgroup y r) : U.BasisTest S :=
  ⟨v, hv, y, r, h⟩

/-- The spherical test `∑_y p(y) · 1_{K y K}` at one place, presented with the given
transversals. -/
def pulledTest (U : HeckeSpectrum F G) {S : Finset (FinitePlace F)} {v : FinitePlace F}
    (hv : v ∉ S) (p : PlaceGroupPoints F G (.inr v) →₀ ℂ)
    (reps : PlaceGroupPoints F G (.inr v) → Finset (PlaceGroupPoints F G (.inr v)))
    (htr : ∀ y ∈ p.support, IsDoubleCosetTransversal (U.K v).toSubgroup y (reps y)) :
    U.SphericalTest S :=
  p.support.attach.toList.map fun (y : {x // x ∈ p.support}) =>
    (p y.1, [U.basisAt hv y.1 (reps y.1) (htr y.1 y.2)])

theorem convolve_pulledTest (U : HeckeSpectrum F G) {S : Finset (FinitePlace F)}
    {v : FinitePlace F} (hv : v ∉ S) (p : PlaceGroupPoints F G (.inr v) →₀ ℂ)
    (reps : PlaceGroupPoints F G (.inr v) → Finset (PlaceGroupPoints F G (.inr v)))
    (htr : ∀ y ∈ p.support, IsDoubleCosetTransversal (U.K v).toSubgroup y (reps y))
    (f : AdelicGroupPoints F G → ℂ) :
    convolve (U.pulledTest (S := S) hv p reps htr) f =
      p.sum (fun y c => c • fun t => ∑ x ∈ reps y, f ((atOnePlace F G v x)⁻¹ * t)) := by
  simp only [convolve, pulledTest, List.map_map, Function.comp_def, List.foldr_cons,
    List.foldr_nil, Finset.sum_map_toList]
  rw [Finsupp.sum, ← Finset.sum_attach p.support]
  rfl

omit [IsAffine G.X.left] in
theorem transform_pulledTest (U : HeckeSpectrum F G) {S : Finset (FinitePlace F)}
    {v : FinitePlace F} (hv : v ∉ S) (p : PlaceGroupPoints F G (.inr v) →₀ ℂ)
    (reps : PlaceGroupPoints F G (.inr v) → Finset (PlaceGroupPoints F G (.inr v)))
    (htr : ∀ y ∈ p.support, IsDoubleCosetTransversal (U.K v).toSubgroup y (reps y))
    (c : U.Family S) :
    transform (U.pulledTest hv p reps htr) c =
      p.sum (fun y β => β * U.eval v (c.value v hv) y) := by
  simp only [transform, pulledTest, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Finset.sum_map_toList]
  rw [Finsupp.sum, ← Finset.sum_attach p.support]
  rfl

end HeckeSpectrum

namespace HeckeStage
variable {F : Type} [Field F] [NumberField F]

/-- On every label occurring in a level expansion, the spherical eigenvalue of a
central double coset is the prescribed central character. -/
theorem eval_central (X : HeckeStage F) {L : X.D.space →ₗ[ℂ] ℂ} {P : X.U.LevelParts X.D}
    (hP : ExpandsAt X.V L P) {S : Finset (FinitePlace F)} (hS : X.V ⊆ S) (g : X.Level S)
    (b : X.U.CAAt X.D S) (hb : b ∈ (P S g).support) (v : FinitePlace F) (hv : v ∉ S)
    (z : Subgroup.center (PlaceGroupPoints F X.G (.inr v))) (w : X.D.X)
    (hw : w.val = atOnePlace F X.G v z.val) :
    X.U.eval v (b.val.value v hv) z.val = (X.D.χ w).val := by
  obtain ⟨u, hu, he⟩ := hP.eigen S hS g [(1, [X.U.centralTest hv z])]
  have hu' : u = (X.D.χ w).val • g := by
    apply Subtype.ext
    rw [hu]
    simp only [convolve, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.foldr_cons, List.foldr_nil, one_smul, add_zero]
    rw [X.U.centralTest_apply hv z w hw g.property.1]
    rfl
  have h := he b
  rw [hu', map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  simp only [transform, BasisTest.value, centralTest, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, one_mul, List.sum_cons, List.sum_nil, add_zero] at h
  exact (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hb) h).symm

/-- A finite linear combination of double cosets acts on the level components by
the corresponding combination of spherical eigenvalues. -/
theorem levelParts_pulled (X : HeckeStage F) {L : X.D.space →ₗ[ℂ] ℂ} {P : X.U.LevelParts X.D}
    (hP : ExpandsAt X.V L P) {S : Finset (FinitePlace F)} (hS : X.V ⊆ S) {v : FinitePlace F}
    (hv : v ∉ S) (p : PlaceGroupPoints F X.G (.inr v) →₀ ℂ)
    (reps : PlaceGroupPoints F X.G (.inr v) → Finset (PlaceGroupPoints F X.G (.inr v)))
    (htr : ∀ y ∈ p.support, IsDoubleCosetTransversal (X.U.K v).toSubgroup y (reps y))
    (g w : X.Level S)
    (hw : w.val = p.sum (fun y c => c • fun t =>
      ∑ x ∈ reps y, g.val ((atOnePlace F X.G v x)⁻¹ * t)))
    (c : X.U.CAAt X.D S) :
    P S w c = p.sum (fun y β => β * X.U.eval v (c.val.value v hv) y) * P S g c := by
  obtain ⟨w', hw', he⟩ := hP.eigen S hS g (X.U.pulledTest hv p reps htr)
  have e : w' = w := by
    apply Subtype.ext
    rw [hw', hw]
    exact X.U.convolve_pulledTest hv p reps htr g.val
  subst e
  rw [he c, X.U.transform_pulledTest]

end HeckeStage

namespace HeckeMatching
variable {F : Type} [Field F] [NumberField F] {X Y : HeckeStage F} (M : HeckeMatching X Y)

/-- Local lifts are unique: by the Satake identity they have the same spherical
character, which separates classes. -/
theorem embedding_matches_unique {v : FinitePlace F} (hv : v ∉ M.T.bad)
    {c' : FrobeniusClass (Y.U.L v).toMatrixLGroup} {c d : FrobeniusClass (X.U.L v).toMatrixLGroup}
    (hc : (M.T.embedding v hv).Matches c' c) (hd : (M.T.embedding v hv).Matches c' d) :
    c = d := by
  apply X.U.separates v (fun h => hv (M.T.target h))
  funext g
  rw [M.T.satake v hv _ _ hc g, M.T.satake v hv _ _ hd g]

variable {S : Finset (FinitePlace F)}

/-- A family related outside `S` to a given auxiliary family is unique. -/
theorem relatedAt_unique (hS : M.T.bad ⊆ S) {b : Y.U.CAAt Y.D S} {a a' : X.U.CAAt X.D S}
    (ha : M.RelatedAt b a) (ha' : M.RelatedAt b a') : a = a' := by
  obtain ⟨⟨g, va⟩, pa⟩ := a
  obtain ⟨⟨g', va'⟩, pa'⟩ := a'
  have e : va = va' := by
    funext v h
    exact M.embedding_matches_unique (fun k => h (hS k)) (ha v h _) (ha' v h _)
  subst e
  rfl

/-- Every label occurring in the auxiliary level expansion lifts uniquely. -/
theorem exists_unique_lift {L : Y.D.space →ₗ[ℂ] ℂ} {P : Y.U.LevelParts Y.D}
    {A : Y.U.ClassParts Y.D} (hS : X.V ⊆ S) (hL : M.Lifts) (hA : M.AtLevel S)
    (hE : Y.StableExpansion L P A) (g : Y.Level S) (b : Y.U.CAAt Y.D S)
    (hb : b ∈ (P S g).support) :
    ∃! a : X.U.CAAt X.D S, M.RelatedAt b a ∧ M.T.transfer.val (classOf b) = classOf a := by
  have bad : ∀ v ∉ S, v ∉ M.T.bad := fun v h k => h (hA.unramified k)
  have lift : ∀ v (h : v ∉ S), ∃ c, (M.T.embedding v (bad v h)).Matches (b.val.value v h) c :=
    fun v h => hL v (bad v h) _ fun z w hw =>
      Y.eval_central hE.level hA.source g b hb v h z w hw
  choose c hc using lift
  obtain ⟨ζ', rat', ext', loc'⟩ := b.property
  obtain ⟨ζ, hζ⟩ := M.T.central ⟨ζ', rat', ext'⟩
  let a : X.U.Family S := ⟨X.good.trans hS, c⟩
  have ha : a ∈ X.U.CAAt X.D S := by
    refine ⟨ζ.char, ζ.rational, ζ.extendsX, ?_⟩
    filter_upwards [loc', hζ] with v l m
    intro hv
    obtain ⟨d, hd, hag⟩ := m (bad v hv) _ (l hv)
    rw [M.embedding_matches_unique (bad v hv) hd (hc v hv)] at hag
    exact hag
  have rel : M.RelatedAt b ⟨a, ha⟩ := fun v h _ => hc v h
  refine ⟨⟨a, ha⟩, ⟨rel, ?_⟩, fun a' h' => M.relatedAt_unique hA.unramified h'.1 rel⟩
  refine (M.T.transfer.property _ _).mpr ?_
  exact ⟨S, S, b.val, a, rfl, rfl, Eventually.of_forall fun v _ _ h => hc v h⟩

variable (S)

/-- The unit vector at the unique family related to `b`, or zero if there is none. -/
def liftVector (b : Y.U.CAAt Y.D S) : ↥(X.U.CAAt X.D S) →₀ ℂ :=
  if h : ∃ a, M.RelatedAt b a then Finsupp.single h.choose 1 else 0

/-- Summation over the fibres of `RelatedAt`, as a linear map. -/
def levelMap : (↥(Y.U.CAAt Y.D S) →₀ ℂ) →ₗ[ℂ] (↥(X.U.CAAt X.D S) →₀ ℂ) :=
  Finsupp.linearCombination ℂ (M.liftVector S)

variable {S}

theorem liftVector_apply (hS : M.T.bad ⊆ S) (b : Y.U.CAAt Y.D S) (a : X.U.CAAt X.D S) :
    M.liftVector S b a = if M.RelatedAt b a then 1 else 0 := by
  unfold liftVector
  by_cases h : ∃ a, M.RelatedAt b a
  · rw [dite_eq_left h, Finsupp.single_apply]
    by_cases k : M.RelatedAt b a
    · rw [ite_eq_left (M.relatedAt_unique hS h.choose_spec k), ite_eq_left k]
    · rw [ite_eq_right k, ite_eq_right]
      intro e
      exact k (e ▸ h.choose_spec)
  · rw [dite_eq_right h, ite_eq_right (fun k => h ⟨a, k⟩)]
    rfl

theorem liftVector_eq (hS : M.T.bad ⊆ S) {b : Y.U.CAAt Y.D S} {a : X.U.CAAt X.D S}
    (ha : M.RelatedAt b a) : M.liftVector S b = Finsupp.single a 1 := by
  have h : ∃ a, M.RelatedAt b a := ⟨a, ha⟩
  rw [liftVector, dite_eq_left h, M.relatedAt_unique hS h.choose_spec ha]

theorem levelMap_apply (hS : M.T.bad ⊆ S) (z : ↥(Y.U.CAAt Y.D S) →₀ ℂ) (a : X.U.CAAt X.D S) :
    M.levelMap S z a = M.levelTerm z a := by
  rw [levelMap, Finsupp.linearCombination_apply, Finsupp.sum_apply, levelTerm]
  apply Finsupp.sum_congr
  intro b _
  rw [Finsupp.smul_apply, M.liftVector_apply hS, smul_eq_mul]
  split_ifs <;> simp

theorem levelMap_support (z : ↥(Y.U.CAAt Y.D S) →₀ ℂ) :
    (M.levelMap S z).support ⊆ z.support.biUnion fun b => (M.liftVector S b).support := by
  rw [levelMap, Finsupp.linearCombination_apply]
  exact Finsupp.support_sum.trans (Finset.biUnion_mono fun b _ => Finsupp.support_smul)

/-- If every label of `z` lifts compatibly with the global transfer, regrouping the
lifted vector by global classes is the transfer of the regrouped vector. -/
theorem levelMap_mapDomain (hS : M.T.bad ⊆ S) (z : ↥(Y.U.CAAt Y.D S) →₀ ℂ)
    (hz : ∀ b ∈ z.support, ∃ a, M.RelatedAt b a ∧ M.T.transfer.val (classOf b) = classOf a) :
    Finsupp.mapDomain classOf (M.levelMap S z) =
      Finsupp.mapDomain (M.T.transfer.val ∘ classOf) z := by
  have e : ∀ y : ↥(X.U.CAAt X.D S) →₀ ℂ,
      Finsupp.mapDomain classOf y = Finsupp.mapDomain.addMonoidHom classOf y := fun _ => rfl
  rw [levelMap, Finsupp.linearCombination_apply, e, map_finsuppSum]
  conv_rhs => unfold Finsupp.mapDomain
  apply Finsupp.sum_congr
  intro b hb
  obtain ⟨a, ha, ht⟩ := hz b hb
  rw [M.liftVector_eq hS ha, Finsupp.smul_single_one, ← e, Finsupp.mapDomain_single,
    Function.comp_apply, ht]

theorem levelTerm_eq_sum (z : ↥(Y.U.CAAt Y.D S) →₀ ℂ) {s : Finset ↥(Y.U.CAAt Y.D S)}
    (hs : z.support ⊆ s) (a : X.U.CAAt X.D S) :
    M.levelTerm z a = ∑ b ∈ s, if M.RelatedAt b a then z b else 0 :=
  Finsupp.sum_of_support_subset z hs _ fun _ _ => by simp

/-- Every ambient test at the level has a matching auxiliary test at the level. -/
theorem exists_rep (hA : M.AtLevel S) (f : X.Level S) :
    ∃ g : Y.Level S, M.Matches (includeLevel f) (includeLevel g) := by
  obtain ⟨b, hb⟩ := f.property.1.2.2.2
  obtain ⟨b', hb'⟩ := hA.transfer b
  obtain ⟨g, -, hg⟩ := hb' f hb
  exact ⟨g, hg⟩

/-- A chosen matching representative. -/
def levelRep (hA : M.AtLevel S) (f : X.Level S) : Y.Level S := (M.exists_rep hA f).choose

theorem levelRep_matches (hA : M.AtLevel S) (f : X.Level S) :
    M.Matches (includeLevel f) (includeLevel (M.levelRep hA f)) :=
  (M.exists_rep hA f).choose_spec

variable {L : Y.D.space →ₗ[ℂ] ℂ} {P : Y.U.LevelParts Y.D} {A : Y.U.ClassParts Y.D}

theorem levelParts_eq (hA : M.AtLevel S) (hE : Y.StableExpansion L P A) {f : X.Level S}
    {g g' : Y.Level S} (h : M.Matches (includeLevel f) (includeLevel g))
    (h' : M.Matches (includeLevel f) (includeLevel g')) : P S g = P S g' :=
  hE.stableAt S hA.source g g' (Eq.trans (Eq.symm h) h')

/-- The ambient linear expansion, computed from any matching representative. -/
def termMap (hA : M.AtLevel S) (hE : Y.StableExpansion L P A) :
    X.Level S →ₗ[ℂ] (↥(X.U.CAAt X.D S) →₀ ℂ) where
  toFun f := M.levelMap S (P S (M.levelRep hA f))
  map_add' f f' := by
    have h : M.Matches (includeLevel (f + f'))
        (includeLevel (M.levelRep hA f + M.levelRep hA f')) := by
      unfold Matches
      rw [includeLevel_add, includeLevel_add, map_add, map_add]
      exact congrArg₂ (· + ·) (M.levelRep_matches hA f) (M.levelRep_matches hA f')
    rw [M.levelParts_eq hA hE (M.levelRep_matches hA (f + f')) h, map_add, map_add]
  map_smul' c f := by
    have h : M.Matches (includeLevel (c • f)) (includeLevel (c • M.levelRep hA f)) := by
      unfold Matches
      rw [includeLevel_smul, includeLevel_smul, map_smul, map_smul]
      exact congrArg (c • ·) (M.levelRep_matches hA f)
    rw [M.levelParts_eq hA hE (M.levelRep_matches hA (c • f)) h, map_smul, map_smul]
    rfl

theorem termMap_eq (hA : M.AtLevel S) (hE : Y.StableExpansion L P A) {f : X.Level S}
    {g : Y.Level S} (h : M.Matches (includeLevel f) (includeLevel g)) :
    M.termMap hA hE f = M.levelMap S (P S g) :=
  congrArg (M.levelMap S) (M.levelParts_eq hA hE (M.levelRep_matches hA f) h)

/-- The eigenrelation for a single double coset, from the spherical fundamental
lemma and the Satake identity. -/
theorem termMap_basis (hA : M.AtLevel S) (hE : Y.StableExpansion L P A)
    (bt : X.U.BasisTest S) (f u : X.Level S) (hu : u.val = bt.apply f.val)
    (a : X.U.CAAt X.D S) :
    M.termMap hA hE u a = bt.value a.val * M.termMap hA hE f a := by
  have hv : bt.v ∉ M.T.bad := fun h => bt.outside (hA.unramified h)
  obtain ⟨w, ⟨reps, htr, hw⟩, hm⟩ :=
    hA.fundamental bt f u (M.levelRep hA f) (M.levelRep_matches hA f) hu
  have he := Y.levelParts_pulled hE.level hA.source bt.outside _ reps htr (M.levelRep hA f) w hw
  rw [M.termMap_eq hA hE hm, M.termMap_eq hA hE (M.levelRep_matches hA f),
    M.levelMap_apply hA.unramified, M.levelMap_apply hA.unramified,
    M.levelTerm_eq_sum _ (Finset.subset_union_left (s₂ := (P S (M.levelRep hA f)).support)),
    M.levelTerm_eq_sum _ (Finset.subset_union_right (s₁ := (P S w).support)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases k : M.RelatedAt b a
  · rw [ite_eq_left k, ite_eq_left k, he b, BasisTest.value,
      M.T.satake bt.v hv _ _ (k bt.v bt.outside hv)]
  · rw [ite_eq_right k, ite_eq_right k, mul_zero]

/-- The eigenrelation for a word in double cosets. -/
theorem termMap_word (hA : M.AtLevel S) (hE : Y.StableExpansion L P A)
    (hclose : ∀ (h : X.U.SphericalTest S) (f : X.Level S), ∃ u : X.Level S,
      u.val = convolve h f.val)
    (ws : List (X.U.BasisTest S)) (f : X.Level S) :
    ∃ u : X.Level S, u.val = ws.foldr BasisTest.apply f.val ∧
      ∀ a, M.termMap hA hE u a = (ws.map fun bt => bt.value a.val).prod * M.termMap hA hE f a := by
  induction ws with
  | nil => exact ⟨f, rfl, fun a => by simp⟩
  | cons bt ws ih =>
    obtain ⟨u, hu, hua⟩ := ih
    obtain ⟨u', hu'⟩ := hclose [(1, [bt])] u
    have hu'' : u'.val = bt.apply u.val := by
      rw [hu']
      simp [convolve]
    refine ⟨u', ?_, fun a => ?_⟩
    · rw [hu'', hu]
      rfl
    · rw [M.termMap_basis hA hE bt u u' hu'' a, hua a, List.map_cons, List.prod_cons, mul_assoc]

/-- The eigenrelation for an arbitrary presentation of a spherical test. -/
theorem termMap_eigen (hA : M.AtLevel S) (hE : Y.StableExpansion L P A)
    (hclose : ∀ (h : X.U.SphericalTest S) (f : X.Level S), ∃ u : X.Level S,
      u.val = convolve h f.val)
    (h : X.U.SphericalTest S) (f u : X.Level S) (hu : u.val = convolve h f.val)
    (a : X.U.CAAt X.D S) :
    M.termMap hA hE u a = transform h a.val * M.termMap hA hE f a := by
  induction h generalizing u with
  | nil =>
    have e : u = 0 := Subtype.ext (by rw [hu]; simp [convolve])
    simp [e, transform]
  | cons t h ih =>
    obtain ⟨u1, hu1, hua1⟩ := M.termMap_word hA hE hclose t.2 f
    obtain ⟨u2, hu2⟩ := hclose h f
    have e : u = t.1 • u1 + u2 := by
      apply Subtype.ext
      have hc : convolve (t :: h) f.val =
          t.1 • t.2.foldr BasisTest.apply f.val + convolve h f.val := by
        simp [convolve]
      rw [hu, hc, ← hu1, ← hu2]
      rfl
    have ht : transform (t :: h) a.val =
        t.1 * (t.2.map fun bt => bt.value a.val).prod + transform h a.val := by
      simp [transform]
    rw [e, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hua1 a,
      ih u2 hu2, ht]
    ring

/-- Regrouping the ambient expansion by global classes. -/
theorem termMap_group (hS : X.V ⊆ S) (hL : M.Lifts) (hA : M.AtLevel S)
    (hE : Y.StableExpansion L P A) (f : X.Level S) (g : Y.D.space)
    (h : M.Matches (includeLevel f) g) :
    Finsupp.mapDomain classOf (M.termMap hA hE f) = M.classTerm id (A g) := by
  have hr := M.levelRep_matches hA f
  change Finsupp.mapDomain classOf (M.levelMap S (P S (M.levelRep hA f))) = _
  rw [M.levelMap_mapDomain hA.unramified _
      (fun b hb => (M.exists_unique_lift hS hL hA hE _ b hb).exists),
    Finsupp.mapDomain_comp, hE.global.group S hA.source,
    hE.stable _ g (Eq.trans (Eq.symm hr) h)]
  rfl

end HeckeMatching

open HeckeMatching

theorem heckeTerm : HeckeTermStatement := by
  intro F _ _ X Y M S hS hL hA hclose L P A hE
  refine ⟨fun g b hb => M.exists_unique_lift hS hL hA hE g b hb, ?_⟩
  have level : ∀ (f : X.Level S) (g : Y.Level S), M.Matches (includeLevel f) (includeLevel g) →
      ∀ a, M.termMap hA hE f a = M.levelTerm (P S g) a := fun f g h a => by
    rw [M.termMap_eq hA hE h, M.levelMap_apply hA.unramified]
  refine ⟨M.termMap hA hE, ⟨level, fun f g h => ?_, fun b => ?_,
    M.termMap_eigen hA hE hclose, M.termMap_group hS hL hA hE⟩, fun R hR => ?_⟩
  · have hg := M.termMap_group hS hL hA hE f g h
    rw [← Finsupp.sum_mapDomain_index (h := fun _ z => z) (fun _ => rfl) (fun _ _ _ => rfl), hg,
      classTerm, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hE.global.total g
  · obtain ⟨b', hb'⟩ := hA.transfer b
    obtain ⟨C, hC⟩ := hE.level.bound S hA.source b'
    refine ⟨C.biUnion fun c => (M.liftVector S c).support, fun f hf => ?_⟩
    obtain ⟨g, hgb, hg⟩ := hb' f hf
    rw [M.termMap_eq hA hE hg]
    exact (M.levelMap_support _).trans (Finset.biUnion_subset_biUnion_of_subset_left _ (hC g hgb))
  · apply LinearMap.ext
    intro f
    apply Finsupp.ext
    intro a
    rw [hR.level f _ (M.levelRep_matches hA f) a, level f _ (M.levelRep_matches hA f) a]

end Langlands.Stabilization.Global
