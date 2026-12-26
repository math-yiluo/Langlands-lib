import Langlands.Representation.Parahoric.Inflation

/-! # Iwahori decompositions of profinite groups

An Iwahori decomposition `(U, L, V)` of a topological group in the sense of Dat,
Définition 2.1, with its basis of open normal subgroups `K i`; the averaging data at
each finite level `G ⧸ K i`; and independence of level for parahoric restriction and
induction. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Parahoric

open CategoryTheory SmoothRep
open scoped Pointwise

universe u

/-- An Iwahori decomposition `(U, L, V)` of `G` (Dat, Définition 2.1): closed
subgroups `U`, `V` normalized by a closed subgroup `L`, with bijective product map
`U × L × V → G`, and a basis `K` of neighbourhoods of `1` formed by open normal
subgroups with `K i = (U ⊓ K i) (L ⊓ K i) (V ⊓ K i)`. -/
structure Iwahori (G : Type u) [Group G] [TopologicalSpace G] where
  U : Subgroup G
  L : Subgroup G
  V : Subgroup G
  isClosed_U : IsClosed (U : Set G)
  isClosed_L : IsClosed (L : Set G)
  isClosed_V : IsClosed (V : Set G)
  normU : L ≤ Subgroup.normalizer (U : Set G)
  normV : L ≤ Subgroup.normalizer (V : Set G)
  bijective : Function.Bijective fun x : U × L × V => x.1.val * x.2.1.val * x.2.2.val
  K : ℕ → Subgroup G
  isOpen_K : ∀ i, IsOpen (K i : Set G)
  normal_K : ∀ i, (K i).Normal
  basis : (nhds (1 : G)).HasBasis (fun _ => True) fun i => (K i : Set G)
  decomp : ∀ i, ((U ⊓ K i : Subgroup G) : Set G) * ((L ⊓ K i : Subgroup G) : Set G) *
    ((V ⊓ K i : Subgroup G) : Set G) = K i

section Descent

variable {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]

/-- A finite-dimensional smooth representation is trivial on an open neighbourhood
of `1`. -/
theorem exists_open_trivial (M : S A) [FiniteDimensional ℂ M] :
    ∃ W : Set A, IsOpen W ∧ (1 : A) ∈ W ∧ ∀ a ∈ W, ∀ m : M, M.representation a m = m := by
  let b := Module.finBasis ℂ M
  choose J hJ using fun j => M.isSmooth (b j)
  refine ⟨⋂ j, (J j : Set A), isOpen_iInter_of_finite fun j => (J j).isOpen,
    Set.mem_iInter.mpr fun j => (J j).one_mem, fun a ha m => ?_⟩
  have hb : ∀ j, M.representation a (b j) = b j := fun j =>
    hJ j ⟨a, Set.mem_iInter.mp ha j⟩
  have : M.representation a = LinearMap.id := b.ext fun j => hb j
  rw [this]
  rfl

/-- The action of `B` on a representation of `A` that is trivial on the kernel of a
surjective homomorphism `q : A →* B`. -/
def descendRep (q : A →* B) (hq : Function.Surjective q) (M : S A)
    (hM : ∀ a, q a = 1 → ∀ m : M, M.representation a m = m) : Representation ℂ B M :=
  (Units.coeHom (Module.End ℂ M)).comp
    (q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)
      (⟨M.representation.asGroupHom, fun a ha => MonoidHom.mem_ker.mpr (Units.ext (by
        rw [Representation.asGroupHom_apply, Units.val_one]
        exact LinearMap.ext (hM a (MonoidHom.mem_ker.mp ha))))⟩ :
        {g : A →* (Module.End ℂ M)ˣ // q.ker ≤ g.ker}))

omit [TopologicalSpace B] in
/-- The descended action of `q a` is the action of `a`. -/
theorem descendRep_apply (q : A →* B) (hq : Function.Surjective q) (M : S A)
    (hM : ∀ a, q a = 1 → ∀ m : M, M.representation a m = m) (a : A) :
    descendRep q hq M hM (q a) = M.representation a := by
  unfold descendRep
  rw [MonoidHom.comp_apply, q.liftOfRightInverse_comp_apply]
  exact Representation.asGroupHom_apply _ a

/-- A smooth representation of `A` trivial on the kernel of a surjection `q` onto a
discrete group `B`, as a smooth representation of `B`. -/
def descend [DiscreteTopology B] (q : A →* B) (hq : Function.Surjective q) (M : S A)
    (hM : ∀ a, q a = 1 → ∀ m : M, M.representation a m = m) : S B :=
  SmoothRep.of (descendRep q hq M hM) fun m => ⟨⟨⊥, isOpen_discrete _⟩, fun b => by
    have hb : b.val = 1 := Subgroup.mem_bot.mp b.property
    have h1 : descendRep q hq M hM b.val = 1 := by rw [hb, map_one]
    exact LinearMap.congr_fun h1 m⟩

/-- Inflating the descended representation gives back the original one. -/
def descendIso [DiscreteTopology B] (q : A →* B) (hq : Function.Surjective q)
    (hc : Continuous q) (M : S A)
    (hM : ∀ a, q a = 1 → ∀ m : M, M.representation a m = m) :
    (pull q hc).obj (descend q hq M hM) ≅ M :=
  SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective
    { toLinearMap := LinearMap.id
      isIntertwining' := fun a => LinearMap.ext fun m => by
        change descendRep q hq M hM (q a) m = M.representation a m
        rw [descendRep_apply] }
    Function.bijective_id)

end Descent

namespace Iwahori

variable {G : Type u} [Group G] [TopologicalSpace G] (I : Iwahori G)

instance normal (i : ℕ) : (I.K i).Normal := I.normal_K i

theorem exists_mul_mul (i : ℕ) {k : G} (hk : k ∈ I.K i) :
    ∃ u ∈ I.U ⊓ I.K i, ∃ l ∈ I.L ⊓ I.K i, ∃ v ∈ I.V ⊓ I.K i, u * l * v = k := by
  have h : k ∈ ((I.U ⊓ I.K i : Subgroup G) : Set G) * ((I.L ⊓ I.K i : Subgroup G) : Set G) *
      ((I.V ⊓ I.K i : Subgroup G) : Set G) := by
    rw [I.decomp i]
    exact hk
  obtain ⟨_, ⟨u, hu, l, hl, rfl⟩, v, hv, rfl⟩ := h
  exact ⟨u, hu, l, hl, v, hv, rfl⟩

/-- The averaging data of the decomposition; the middle homomorphism is the
inclusion of `L`. -/
def pair : Pair I.L.subtype where
  U := I.U
  V := I.V
  cont := continuous_subtype_val
  normU l := I.normU l.property
  normV l := I.normV l.property

/-- The middle group at level `i`: the image of `L` in `G ⧸ K i`. -/
abbrev levelL (i : ℕ) : Subgroup (G ⧸ I.K i) := I.L.map (QuotientGroup.mk' (I.K i))

/-- The averaging data at level `i`, given by the images of `U`, `L`, `V` in `G ⧸ K i`. -/
def levelPair (i : ℕ) : Pair (I.levelL i).subtype where
  U := I.U.map (QuotientGroup.mk' (I.K i))
  V := I.V.map (QuotientGroup.mk' (I.K i))
  cont := continuous_subtype_val
  normU l := by
    obtain ⟨_, l, hl, rfl⟩ := l
    exact Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _ (I.normU hl))
  normV l := by
    obtain ⟨_, l, hl, rfl⟩ := l
    exact Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _ (I.normV hl))

variable [IsTopologicalGroup G]

instance discrete (i : ℕ) : DiscreteTopology (G ⧸ I.K i) :=
  QuotientGroup.discreteTopology (I.isOpen_K i)

/-- The quotient map from `G` to level `i`. -/
def levelHom (i : ℕ) : I.pair.Hom (I.levelPair i) where
  q := QuotientGroup.mk' (I.K i)
  qL := (QuotientGroup.mk' (I.K i)).subgroupMap I.L
  cont := continuous_quot_mk
  contL := (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  comm _ := rfl
  mapU := rfl
  mapV := rfl

/-- The quotient map from level `j` to a coarser level `i`. -/
def changeHom {i j : ℕ} (h : I.K j ≤ I.K i) : (I.levelPair j).Hom (I.levelPair i) where
  q := QuotientGroup.map (I.K j) (I.K i) (MonoidHom.id G) h
  qL := ((QuotientGroup.map (I.K j) (I.K i) (MonoidHom.id G) h).comp
      (I.levelL j).subtype).codRestrict (I.levelL i) (by
    rintro ⟨_, l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩)
  cont := continuous_of_discreteTopology
  contL := continuous_of_discreteTopology
  comm _ := rfl
  mapU := (Subgroup.map_map _ _ _).trans (congrArg (fun f => I.U.map f) (MonoidHom.ext fun _ => rfl))
  mapV := (Subgroup.map_map _ _ _).trans (congrArg (fun f => I.V.map f) (MonoidHom.ext fun _ => rfl))

variable [CompactSpace G]

instance finite (i : ℕ) : Finite (G ⧸ I.K i) := finite_of_compact_of_discrete

/-- Independence of level for parahoric restriction: restricting a representation
inflated from `G ⧸ K i` is inflating its restriction at level `i`. -/
def resLevel (i : ℕ) :
    pull (I.levelHom i).q (I.levelHom i).cont ⋙ I.pair.res ≅
      (I.levelPair i).res ⋙ pull (I.levelHom i).qL (I.levelHom i).contL :=
  (I.levelHom i).resInfl

/-- Independence of level for parahoric induction: inducing a representation inflated
from the level-`i` middle group is inflating its induction at level `i`. -/
def indLevel (i : ℕ) :
    pull (I.levelHom i).qL (I.levelHom i).contL ⋙ I.pair.ind ≅
      (I.levelPair i).ind ⋙ pull (I.levelHom i).q (I.levelHom i).cont :=
  (I.levelHom i).indInfl (QuotientGroup.mk'_surjective _)
    ((QuotientGroup.mk' (I.K i)).subgroupMap_surjective I.L) fun k hk => by
      obtain ⟨u, hu, l, hl, v, hv, e⟩ := I.exists_mul_mul i ((QuotientGroup.eq_one_iff k).mp hk)
      exact ⟨u, hu.1, ⟨l, hl.1⟩, Subtype.ext ((QuotientGroup.eq_one_iff l).mpr hl.2), v, hv.1, e⟩

/-- Restriction at level `j` of a representation inflated from a coarser level `i`. -/
def resChange {i j : ℕ} (h : I.K j ≤ I.K i) :
    pull (I.changeHom h).q (I.changeHom h).cont ⋙ (I.levelPair j).res ≅
      (I.levelPair i).res ⋙ pull (I.changeHom h).qL (I.changeHom h).contL :=
  (I.changeHom h).resInfl

/-- Induction at level `j` of a representation inflated from a coarser level `i`. -/
def indChange {i j : ℕ} (h : I.K j ≤ I.K i) :
    pull (I.changeHom h).qL (I.changeHom h).contL ⋙ (I.levelPair j).ind ≅
      (I.levelPair i).ind ⋙ pull (I.changeHom h).q (I.changeHom h).cont :=
  (I.changeHom h).indInfl
    (fun x => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨(g : G ⧸ I.K j), rfl⟩)
    (by
      rintro ⟨_, l, hl, rfl⟩
      exact ⟨⟨(l : G ⧸ I.K j), l, hl, rfl⟩, rfl⟩)
    (fun x hx => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨u, hu, l, hl, v, hv, e⟩ :=
        I.exists_mul_mul i ((QuotientGroup.eq_one_iff g).mp hx)
      refine ⟨(u : G ⧸ I.K j), Subgroup.mem_map_of_mem _ hu.1, ⟨(l : G ⧸ I.K j), l, hl.1, rfl⟩,
        Subtype.ext ((QuotientGroup.eq_one_iff l).mpr hl.2), (v : G ⧸ I.K j),
        Subgroup.mem_map_of_mem _ hv.1, ?_⟩
      rw [← e]
      rfl)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A finite-dimensional smooth representation of `L` is trivial on `L ⊓ K i` for
some level `i`. -/
theorem exists_level_trivial (M : S I.L) [FiniteDimensional ℂ M] :
    ∃ i, ∀ l : I.L, l.val ∈ I.K i → ∀ m : M, M.representation l m = m := by
  obtain ⟨W, hW, h1, hWM⟩ := exists_open_trivial M
  obtain ⟨W', hW', hWeq⟩ := isOpen_induced_iff.mp hW
  have h1' : (1 : G) ∈ W' := by
    rw [← hWeq] at h1
    exact h1
  obtain ⟨i, -, hi⟩ := I.basis.mem_iff.mp (hW'.mem_nhds h1')
  refine ⟨i, fun l hl => hWM l ?_⟩
  rw [← hWeq]
  exact hi hl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A finite-dimensional smooth representation of `G` is trivial on some `K i`. -/
theorem exists_level_trivial' (N : S G) [FiniteDimensional ℂ N] :
    ∃ i, ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n := by
  obtain ⟨W, hW, h1, hWN⟩ := exists_open_trivial N
  obtain ⟨i, -, hi⟩ := I.basis.mem_iff.mp (hW.mem_nhds h1)
  exact ⟨i, fun g hg => hWN g (hi hg)⟩

/-- A representation of `L` trivial on `L ⊓ K i`, as a representation of the
level-`i` middle group. -/
abbrev descendL (i : ℕ) (M : S I.L)
    (hM : ∀ l : I.L, l.val ∈ I.K i → ∀ m : M, M.representation l m = m) : S (I.levelL i) :=
  descend (I.levelHom i).qL ((QuotientGroup.mk' (I.K i)).subgroupMap_surjective I.L) M
    fun l hl => hM l ((QuotientGroup.eq_one_iff l.val).mp (congrArg Subtype.val hl))

/-- A representation of `G` trivial on `K i`, as a representation of `G ⧸ K i`. -/
abbrev descendG (i : ℕ) (N : S G) (hN : ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n) :
    S (G ⧸ I.K i) :=
  descend (I.levelHom i).q (QuotientGroup.mk'_surjective _) N
    fun g hg => hN g ((QuotientGroup.eq_one_iff g).mp hg)

/-- Parahoric induction of a representation trivial on `L ⊓ K i`, computed at
level `i`. -/
def indOfLevel (i : ℕ) (M : S I.L)
    (hM : ∀ l : I.L, l.val ∈ I.K i → ∀ m : M, M.representation l m = m) :
    I.pair.ind.obj M ≅
      (pull (I.levelHom i).q (I.levelHom i).cont).obj ((I.levelPair i).ind.obj (I.descendL i M hM)) :=
  I.pair.ind.mapIso (descendIso (I.levelHom i).qL
    ((QuotientGroup.mk' (I.K i)).subgroupMap_surjective I.L) (I.levelHom i).contL M
    fun l hl => hM l ((QuotientGroup.eq_one_iff l.val).mp (congrArg Subtype.val hl))).symm ≪≫
    (I.indLevel i).app _

/-- Parahoric restriction of a representation trivial on `K i`, computed at level `i`. -/
def resOfLevel (i : ℕ) (N : S G) (hN : ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n) :
    I.pair.res.obj N ≅
      (pull (I.levelHom i).qL (I.levelHom i).contL).obj ((I.levelPair i).res.obj (I.descendG i N hN)) :=
  I.pair.res.mapIso (descendIso (I.levelHom i).q (QuotientGroup.mk'_surjective _)
    (I.levelHom i).cont N fun g hg => hN g ((QuotientGroup.eq_one_iff g).mp hg)).symm ≪≫
    (I.resLevel i).app _

end Iwahori
end Langlands.Parahoric
