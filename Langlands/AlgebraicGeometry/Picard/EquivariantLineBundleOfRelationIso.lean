import Langlands.AlgebraicGeometry.Picard.EquivariantLineBundle
import Langlands.AlgebraicGeometry.Modules.PullbackTransport
import Langlands.AlgebraicGeometry.Picard.LineBundleAutomorphismScalarProof

/-! # Equivariant line bundles from an isomorphism on the relation scheme -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.EtaleEquivalenceRelation

variable (E : EtaleEquivalenceRelation.{u})

/-- Relatedness of test-scheme points is symmetric. -/
theorem symm_related {T : Scheme.{u}} {a b : T ⟶ E.U} (h : E.Related a b) : E.Related b a := by
  obtain ⟨r, ha, hb⟩ := h
  obtain ⟨r', h₁, h₂⟩ := E.symm T r
  exact ⟨r', h₁.trans hb, h₂.trans ha⟩

end Langlands.AlgebraicGeometry.EtaleEquivalenceRelation

namespace Langlands.AlgebraicGeometry.Picard.RelationIso

open Langlands.Scheme.Modules

variable {U R : Scheme.{u}} {t s : R ⟶ U} (L : LineBundle U)

/-- The cocycle condition for a morphism between the two pullbacks of a line bundle along a
pair of maps `t s : R ⟶ U`: for every triple of test-scheme points related through points of
`R`, transport along the first two points of `R` composes to transport along the third. -/
def RelationCocycle
    (Θ : (Scheme.Modules.pullback t).obj L.obj ⟶ (Scheme.Modules.pullback s).obj L.obj) :
    Prop :=
  ∀ (T : Scheme.{u}) (a b c : T ⟶ U) (r₁ r₂ r₃ : T ⟶ R) (h₁ : r₁ ≫ t = a)
    (h₂ : r₁ ≫ s = b) (h₃ : r₂ ≫ t = b) (h₄ : r₂ ≫ s = c) (h₅ : r₃ ≫ t = a)
    (h₆ : r₃ ≫ s = c),
    transport r₁ h₁ h₂ Θ ≫ transport r₂ h₃ h₄ Θ = transport r₃ h₅ h₆ Θ

variable {L}

/-- The cocycle condition holds as soon as it holds for one universal triple through which
every composable pair of points of `R` factors, provided points of `R` are determined by
their two projections. -/
theorem relationCocycle_of_universal
    (hext : ∀ {T : Scheme.{u}} (r r' : T ⟶ R), r ≫ t = r' ≫ t → r ≫ s = r' ≫ s → r = r')
    (Θ : (Scheme.Modules.pullback t).obj L.obj ⟶ (Scheme.Modules.pullback s).obj L.obj)
    {Y : Scheme.{u}} (q₁ q₂ q₃ : Y ⟶ R) (h : q₁ ≫ s = q₂ ≫ t)
    (ht : q₃ ≫ t = q₁ ≫ t) (hs : q₃ ≫ s = q₂ ≫ s)
    (huniv : ∀ (T : Scheme.{u}) (r₁ r₂ : T ⟶ R), r₁ ≫ s = r₂ ≫ t →
      ∃ k : T ⟶ Y, k ≫ q₁ = r₁ ∧ k ≫ q₂ = r₂)
    (hY : transport q₁ rfl h Θ ≫ transport q₂ rfl rfl Θ = transport q₃ ht hs Θ) :
    RelationCocycle L Θ := by
  intro T a b c r₁ r₂ r₃ h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨k, hk₁, hk₂⟩ := huniv T r₁ r₂ (h₂.trans h₃.symm)
  have hk₃ : k ≫ q₃ = r₃ := by
    apply hext
    · rw [Category.assoc, ht, ← Category.assoc, hk₁, h₁, h₅]
    · rw [Category.assoc, hs, ← Category.assoc, hk₂, h₄, h₆]
  have ha : k ≫ q₁ ≫ t = a := by rw [← Category.assoc, hk₁, h₁]
  have hb : k ≫ q₂ ≫ t = b := by rw [← Category.assoc, hk₂, h₃]
  have hc : k ≫ q₂ ≫ s = c := by rw [← Category.assoc, hk₂, h₄]
  have e := congrArg (transport k ha hc) hY
  rw [transport_comp k ha hb hc, transport_transport_eq q₁ k hk₁ _ _ _ _ h₁ h₂,
    transport_transport_eq q₂ k hk₂ _ _ _ _ h₃ h₄,
    transport_transport_eq q₃ k hk₃ _ _ _ _ h₅ h₆] at e
  exact e

variable (Θ : (Scheme.Modules.pullback t).obj L.obj ≅ (Scheme.Modules.pullback s).obj L.obj)

/-- Transport between two points related through a point of `R`, along a chosen such point. -/
def relationTransport {T : Scheme.{u}} (a b : T ⟶ U) (h : ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = b) :
    (Scheme.Modules.pullback a).obj L.obj ⟶ (Scheme.Modules.pullback b).obj L.obj :=
  transport h.choose h.choose_spec.1 h.choose_spec.2 Θ.hom

/-- When points of `R` are determined by their projections, the relation transport is
transport along any point of `R` over the pair. -/
theorem relationTransport_eq
    (hext : ∀ {T : Scheme.{u}} (r r' : T ⟶ R), r ≫ t = r' ≫ t → r ≫ s = r' ≫ s → r = r')
    {T : Scheme.{u}} {a b : T ⟶ U} (h : ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = b)
    (r : T ⟶ R) (ha : r ≫ t = a) (hb : r ≫ s = b) :
    relationTransport Θ a b h = transport r ha hb Θ.hom := by
  have hr : h.choose = r := hext _ _ (h.choose_spec.1.trans ha.symm)
    (h.choose_spec.2.trans hb.symm)
  exact transport_congr hr _ _ _ _ _

variable {Θ}

theorem relationTransport_trans (hΘ : RelationCocycle L Θ.hom) {T : Scheme.{u}}
    (a b c : T ⟶ U) (hab : ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = b)
    (hbc : ∃ r : T ⟶ R, r ≫ t = b ∧ r ≫ s = c) (hac : ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = c) :
    relationTransport Θ a b hab ≫ relationTransport Θ b c hbc = relationTransport Θ a c hac :=
  hΘ T a b c _ _ _ hab.choose_spec.1 hab.choose_spec.2 hbc.choose_spec.1 hbc.choose_spec.2
    hac.choose_spec.1 hac.choose_spec.2

instance relationTransport_isIso {T : Scheme.{u}} (a b : T ⟶ U)
    (h : ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = b) : IsIso (relationTransport Θ a b h) := by
  unfold relationTransport
  infer_instance

theorem relationTransport_self (hΘ : RelationCocycle L Θ.hom) {T : Scheme.{u}}
    (a : T ⟶ U) (h : ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = a) : relationTransport Θ a a h = 𝟙 _ := by
  have e := relationTransport_trans hΘ a a a h h h
  rw [← cancel_mono (relationTransport Θ a a h), e, Category.id_comp]

theorem relationTransport_precompose
    (hext : ∀ {T : Scheme.{u}} (r r' : T ⟶ R), r ≫ t = r' ≫ t → r ≫ s = r' ≫ s → r = r')
    {T W : Scheme.{u}} (k : W ⟶ T) (a b : T ⟶ U)
    (h : ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = b)
    (h' : ∃ r : W ⟶ R, r ≫ t = k ≫ a ∧ r ≫ s = k ≫ b) :
    relationTransport Θ (k ≫ a) (k ≫ b) h' = transport k rfl rfl (relationTransport Θ a b h) := by
  obtain ⟨r, ha, hb⟩ := id h
  have ha' : (k ≫ r) ≫ t = k ≫ a := by rw [Category.assoc, ha]
  have hb' : (k ≫ r) ≫ s = k ≫ b := by rw [Category.assoc, hb]
  rw [relationTransport_eq Θ hext h r ha hb, relationTransport_eq Θ hext h' (k ≫ r) ha' hb',
    transport_transport_eq r k rfl ha hb rfl rfl ha' hb']

section Rigidified

open Langlands.SchemeModule

variable {Z S₀ R V : Scheme.{u}} {ε : S₀ ⟶ Z} (M : RigidifiedModule ε)
  {t s : R ⟶ Z} {e : V ⟶ R} {g₁ g₂ : V ⟶ S₀}
  (comm₁ : e ≫ t = g₁ ≫ ε) (comm₂ : e ≫ s = g₂ ≫ ε)
  (Θ : (Scheme.Modules.pullback t).obj M.carrier ⟶ (Scheme.Modules.pullback s).obj M.carrier)

/-- The compatibility of a morphism between two pulled-back rigidified modules with the
pulled-back rigidifications along `e`. -/
def IsRigidified : Prop :=
  ((RigidifiedModule.pullback t g₁ comm₁).obj M).rigidification.hom ≫
      (Scheme.Modules.pullback e).map Θ =
    ((RigidifiedModule.pullback s g₂ comm₂).obj M).rigidification.hom

variable {M comm₁ comm₂ Θ}

/-- A rigidified morphism, transported along a point factoring through `e`, intertwines the
transported section maps. -/
theorem IsRigidified.transport_eq (hΘ : IsRigidified M comm₁ comm₂ Θ) {W : Scheme.{u}}
    (k : W ⟶ V) (r : W ⟶ R) (hr : k ≫ e = r) {a b : W ⟶ S₀}
    (ha : k ≫ g₁ = a) (hb : k ≫ g₂ = b) (hta : r ≫ t = a ≫ ε) (hsb : r ≫ s = b ≫ ε) :
    transport a rfl rfl (sectionMap M) ≫ transport r hta hsb Θ =
      unitTransfer (a ≫ ε) (b ≫ ε) ≫ transport b rfl rfl (sectionMap M) := by
  subst hr
  exact transport_sectionMap_comp_of_hom_comp M comm₁ comm₂ Θ hΘ k ha hb hta rfl hsb rfl

/-- The cocycle identity for a rigidified isomorphism on a universal triple whose global
functions come from a base with a section along which the three relation points factor
through `e`. -/
theorem IsRigidified.cocycle (hΘ : IsRigidified M comm₁ comm₂ Θ) [IsIso Θ]
    (hM : IsLocallyFreeRankOne M.carrier)
    {Y W : Scheme.{u}} (q₁ q₂ q₃ : Y ⟶ R) (h : q₁ ≫ s = q₂ ≫ t)
    (ht : q₃ ≫ t = q₁ ≫ t) (hs : q₃ ≫ s = q₂ ≫ s)
    (pr : Y ⟶ W) [IsIso pr.appTop] (σ : W ⟶ Y) (hσ : σ ≫ pr = 𝟙 W)
    (a₁ a₂ a₃ : W ⟶ S₀) (k₁ k₂ k₃ : W ⟶ V)
    (hk₁ : k₁ ≫ e = σ ≫ q₁) (hk₂ : k₂ ≫ e = σ ≫ q₂) (hk₃ : k₃ ≫ e = σ ≫ q₃)
    (h₁₁ : k₁ ≫ g₁ = a₁) (h₁₂ : k₁ ≫ g₂ = a₂) (h₂₁ : k₂ ≫ g₁ = a₂) (h₂₂ : k₂ ≫ g₂ = a₃)
    (h₃₁ : k₃ ≫ g₁ = a₁) (h₃₂ : k₃ ≫ g₂ = a₃) :
    transport q₁ rfl h Θ ≫ transport q₂ rfl rfl Θ = transport q₃ ht hs Θ := by
  have pt : ∀ (k : W ⟶ V) (q : Y ⟶ R) (f : R ⟶ Z) (g : V ⟶ S₀) (a : W ⟶ S₀),
      k ≫ e = σ ≫ q → e ≫ f = g ≫ ε → k ≫ g = a → (σ ≫ q) ≫ f = a ≫ ε := by
    intro k q f g a hk hc hg
    rw [← hk, Category.assoc, hc, ← Category.assoc, hg]
  have e11 := pt k₁ q₁ t g₁ a₁ hk₁ comm₁ h₁₁
  have e12 := pt k₁ q₁ s g₂ a₂ hk₁ comm₂ h₁₂
  have e21 := pt k₂ q₂ t g₁ a₂ hk₂ comm₁ h₂₁
  have e22 := pt k₂ q₂ s g₂ a₃ hk₂ comm₂ h₂₂
  have e31 := pt k₃ q₃ t g₁ a₁ hk₃ comm₁ h₃₁
  have e32 := pt k₃ q₃ s g₂ a₃ hk₃ comm₂ h₃₂
  have N₁ := hΘ.transport_eq k₁ (σ ≫ q₁) hk₁ h₁₁ h₁₂ e11 e12
  have N₂ := hΘ.transport_eq k₂ (σ ≫ q₂) hk₂ h₂₁ h₂₂ e21 e22
  have N₃ := hΘ.transport_eq k₃ (σ ≫ q₃) hk₃ h₃₁ h₃₂ e31 e32
  have u₁ : σ ≫ q₁ ≫ t = a₁ ≫ ε := by rw [← Category.assoc]; exact e11
  have u₂ : σ ≫ q₂ ≫ t = a₂ ≫ ε := by rw [← Category.assoc]; exact e21
  have u₃ : σ ≫ q₂ ≫ s = a₃ ≫ ε := by rw [← Category.assoc]; exact e22
  -- the two sides agree after transport along the section
  have key : transport σ u₁ u₃ (transport q₁ rfl h Θ ≫ transport q₂ rfl rfl Θ) =
      transport σ u₁ u₃ (transport q₃ ht hs Θ) := by
    rw [transport_comp σ u₁ u₂ u₃,
      transport_transport_eq q₁ σ rfl rfl h u₁ u₂ e11 e12 Θ,
      transport_transport_eq q₂ σ rfl rfl rfl u₂ u₃ e21 e22 Θ,
      transport_transport_eq q₃ σ rfl ht hs u₁ u₃ e31 e32 Θ]
    rw [← cancel_epi (transport a₁ rfl rfl (sectionMap M))]
    rw [reassoc_of% N₁, N₂, N₃, unitTransfer_comp_assoc]
  have hC : IsLocallyFreeRankOne ((Scheme.Modules.pullback (q₁ ≫ t)).obj M.carrier) :=
    hM.pullback _
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_isLocallyFreeRankOne hC
    ((transport q₁ rfl h Θ ≫ transport q₂ rfl rfl Θ) ≫ inv (transport q₃ ht hs Θ))
  have hφ : transport q₁ rfl h Θ ≫ transport q₂ rfl rfl Θ = d • transport q₃ ht hs Θ := by
    rw [← Category.id_comp (transport q₃ ht hs Θ), ← Linear.smul_comp, ← hd]
    simp
  rw [hφ, transport_smul] at key
  have hc : σ.appTop d • 𝟙 _ = (1 : Γ(W, ⊤)) • 𝟙
      ((Scheme.Modules.pullback (a₁ ≫ ε)).obj M.carrier) := by
    rw [one_smul, ← cancel_mono (transport σ u₁ u₃ (transport q₃ ht hs Θ)),
      Linear.smul_comp, Category.id_comp]
    exact key
  have hc1 := Langlands.Scheme.Modules.smul_id_injective_of_isLocallyFreeRankOne
    (hM.pullback _) hc
  have hσp : σ.appTop ≫ pr.appTop = 𝟙 _ := by
    rw [← cancel_epi pr.appTop, ← Category.assoc, ← Scheme.Hom.comp_appTop, hσ,
      Scheme.Hom.id_appTop, Category.id_comp, Category.comp_id]
  have hd1 : d = 1 := by
    calc d = pr.appTop (σ.appTop d) := by rw [← CommRingCat.comp_apply, hσp]; rfl
      _ = 1 := by rw [hc1, map_one]
  rw [hφ, hd1, one_smul]

/-- The universal criterion for the cocycle condition, for the line bundle underlying a
rigidified line bundle. -/
theorem relationCocycle_forget_of_universal (L : RigidifiedLineBundle ε)
    (hext : ∀ {T : Scheme.{u}} (r r' : T ⟶ R), r ≫ t = r' ≫ t → r ≫ s = r' ≫ s → r = r')
    (Θ : (Scheme.Modules.pullback t).obj L.obj.carrier ⟶
      (Scheme.Modules.pullback s).obj L.obj.carrier)
    {Y : Scheme.{u}} (q₁ q₂ q₃ : Y ⟶ R) (h : q₁ ≫ s = q₂ ≫ t)
    (ht : q₃ ≫ t = q₁ ≫ t) (hs : q₃ ≫ s = q₂ ≫ s)
    (huniv : ∀ (T : Scheme.{u}) (r₁ r₂ : T ⟶ R), r₁ ≫ s = r₂ ≫ t →
      ∃ k : T ⟶ Y, k ≫ q₁ = r₁ ∧ k ≫ q₂ = r₂)
    (hY : transport q₁ rfl h Θ ≫ transport q₂ rfl rfl Θ = transport q₃ ht hs Θ) :
    RelationCocycle ((RigidifiedLineBundle.forget ε).obj L) Θ :=
  relationCocycle_of_universal (L := (RigidifiedLineBundle.forget ε).obj L) hext Θ q₁ q₂ q₃ h
    ht hs huniv hY

end Rigidified

end Langlands.AlgebraicGeometry.Picard.RelationIso

namespace Langlands.AlgebraicGeometry.Picard.EquivariantLineBundle

open RelationIso

variable {E : EtaleEquivalenceRelation.{u}} {L : LineBundle E.U} {R : Scheme.{u}}
  {t s : R ⟶ E.U}
  (hrel : ∀ {T : Scheme.{u}} (a b : T ⟶ E.U), E.Related a b ↔ ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = b)
  (hext : ∀ {T : Scheme.{u}} (r r' : T ⟶ R), r ≫ t = r' ≫ t → r ≫ s = r' ≫ s → r = r')
  (Θ : (Scheme.Modules.pullback t).obj L.obj ≅ (Scheme.Modules.pullback s).obj L.obj)

include hrel in
theorem relationTransport_comp_symm (hΘ : RelationCocycle L Θ.hom) {T : Scheme.{u}}
    (a b : T ⟶ E.U) (hab : E.Related a b) (hba : E.Related b a) :
    relationTransport Θ a b ((hrel a b).1 hab) ≫ relationTransport Θ b a ((hrel b a).1 hba) =
      𝟙 _ := by
  rw [relationTransport_trans hΘ a b a _ _ ((hrel a a).1 (E.refl _ a)),
    relationTransport_self hΘ]

/-- The transport isomorphism of `ofRelationIso` on a related pair. -/
def relationTransportIso (hΘ : RelationCocycle L Θ.hom) {T : Scheme.{u}} (a b : T ⟶ E.U)
    (h : E.Related a b) : (LineBundle.pullback a).obj L ≅ (LineBundle.pullback b).obj L :=
  ObjectProperty.isoMk _
    { hom := relationTransport Θ a b ((hrel a b).1 h)
      inv := relationTransport Θ b a ((hrel b a).1 (E.symm_related h))
      hom_inv_id := relationTransport_comp_symm hrel Θ hΘ a b h (E.symm_related h)
      inv_hom_id := relationTransport_comp_symm hrel Θ hΘ b a (E.symm_related h) h }

theorem relationTransportIso_hom (hΘ : RelationCocycle L Θ.hom) {T : Scheme.{u}}
    (a b : T ⟶ E.U) (h : E.Related a b) :
    (relationTransportIso hrel Θ hΘ a b h).hom.hom = relationTransport Θ a b ((hrel a b).1 h) :=
  rfl

theorem relationTransportIso_self (hΘ : RelationCocycle L Θ.hom) {T : Scheme.{u}}
    (a : T ⟶ E.U) (h : E.Related a a) : relationTransportIso hrel Θ hΘ a a h = Iso.refl _ := by
  ext1
  apply ObjectProperty.hom_ext
  rw [relationTransportIso_hom]
  exact relationTransport_self hΘ a _

theorem relationTransportIso_trans (hΘ : RelationCocycle L Θ.hom) {T : Scheme.{u}}
    (a b c : T ⟶ E.U) (hab : E.Related a b) (hbc : E.Related b c) (hac : E.Related a c) :
    relationTransportIso hrel Θ hΘ a b hab ≪≫ relationTransportIso hrel Θ hΘ b c hbc =
      relationTransportIso hrel Θ hΘ a c hac := by
  ext1
  apply ObjectProperty.hom_ext
  change relationTransport Θ a b ((hrel a b).1 hab) ≫ relationTransport Θ b c ((hrel b c).1 hbc) =
    relationTransport Θ a c ((hrel a c).1 hac)
  exact relationTransport_trans hΘ a b c _ _ _

include hext in
theorem relationTransportIso_precompose (hΘ : RelationCocycle L Θ.hom) {T W : Scheme.{u}}
    (k : W ⟶ T) (a b : T ⟶ E.U) (h : E.Related a b) (h' : E.Related (k ≫ a) (k ≫ b)) :
    relationTransportIso hrel Θ hΘ (k ≫ a) (k ≫ b) h' =
      ((LineBundle.pullbackComp k a).app L).symm ≪≫
        (LineBundle.pullback k).mapIso (relationTransportIso hrel Θ hΘ a b h) ≪≫
          (LineBundle.pullbackComp k b).app L := by
  ext1
  apply ObjectProperty.hom_ext
  change RelationIso.relationTransport Θ (k ≫ a) (k ≫ b) ((hrel _ _).1 h') =
    (Scheme.Modules.pullbackComp k a).inv.app L.obj ≫
      (Scheme.Modules.pullback k).map (relationTransport Θ a b ((hrel a b).1 h)) ≫
        (Scheme.Modules.pullbackComp k b).hom.app L.obj
  rw [relationTransport_precompose hext k a b _ _]
  unfold Langlands.Scheme.Modules.transport
  have e₁ : (Langlands.Scheme.Modules.compIso k a (k ≫ a) rfl L.obj).inv =
      (Scheme.Modules.pullbackComp k a).inv.app L.obj := by
    rw [← cancel_epi (Langlands.Scheme.Modules.compIso k a (k ≫ a) rfl L.obj).hom,
      Iso.hom_inv_id, Langlands.Scheme.Modules.compIso_hom,
      SchemeModule.RigidifiedModule.compHom_rfl, Iso.hom_inv_id_app]
    rfl
  rw [e₁, Langlands.Scheme.Modules.compIso_hom, SchemeModule.RigidifiedModule.compHom_rfl]

/-- Let `t s : R ⟶ E.U` present the relation `E` on test-scheme points, with points of `R`
determined by their two projections. An isomorphism between the two pullbacks of a line bundle
to `R` which satisfies the cocycle condition defines an actual equivariant line bundle; its
transport on a related pair is the transport through the unique point of `R` over that pair. -/
def ofRelationIso (hΘ : RelationCocycle L Θ.hom) : EquivariantLineBundle E where
  bundle := L
  transport a b h := relationTransportIso hrel Θ hΘ a b h
  transport_self a h := relationTransportIso_self hrel Θ hΘ a h
  transport_trans a b c hab hbc hac := relationTransportIso_trans hrel Θ hΘ a b c hab hbc hac
  transport_precompose k a b h h' := relationTransportIso_precompose hrel hext Θ hΘ k a b h h'

@[simp] theorem ofRelationIso_bundle (hΘ : RelationCocycle L Θ.hom) :
    (ofRelationIso hrel hext Θ hΘ).bundle = L := rfl

theorem ofRelationIso_transport (hΘ : RelationCocycle L Θ.hom) {T : Scheme.{u}}
    (a b : T ⟶ E.U) (h : E.Related a b) :
    (ofRelationIso hrel hext Θ hΘ).transport a b h = relationTransportIso hrel Θ hΘ a b h := rfl

end Langlands.AlgebraicGeometry.Picard.EquivariantLineBundle
